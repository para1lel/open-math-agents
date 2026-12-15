import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1

/-!
# A square or an octagon through order sixteen

This is a kernel verification of the small-order case. For the known SAT
bound through order 23 see D. Garcia, arXiv:2609.04686. No data from that
search are needed here. The theorem below only needs a nonempty graph of
minimum degree three. It allows triangles and arbitrary larger degrees.

The labelling invariant and grouping adapt @hadijannat's cubic checker
(PR #273607). The three masks now count *lower bounds* on residual degrees.
Even a vertex with zero remaining demand can serve as a neighbour. The
search introduces new labels on demand and takes the first old neighbour
when one is available. Only pivots and child references are supplied. The
kernel computes all forbidden endpoints by traversing simple paths of
length three and seven in each partial graph and checks every branch.
-/


open SimpleGraph Finset
namespace SmallOctagon

def mark (i : ℕ) := Nat.shiftLeft 1 i
def below (m : ℕ) := Nat.sub (mark m) 1
def diff (a b : ℕ) := Nat.xor a (Nat.land a b)
def pos (i j : ℕ) := Nat.add (Nat.mul 16 i) j
def link (i j : ℕ) := Nat.lor (mark (pos i j)) (mark (pos j i))
theorem bit_mark (i j : ℕ) : (mark i).testBit j = decide (i = j) := by
  change (1 <<< i).testBit j = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem bit_below (m j : ℕ) : (below m).testBit j = decide (j < m) := by
  change ((1 <<< m) - 1).testBit j = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem bit_diff (a b j : ℕ) :
    (diff a b).testBit j = (a.testBit j && !b.testBit j) := by
  change (a ^^^ (a &&& b)).testBit j = _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit j <;> cases b.testBit j <;> rfl

theorem bit_or (a b j : ℕ) :
    (Nat.lor a b).testBit j = (a.testBit j || b.testBit j) := Nat.testBit_or _ _ _

theorem bit_and (a b j : ℕ) :
    (Nat.land a b).testBit j = (a.testBit j && b.testBit j) := Nat.testBit_and _ _ _

theorem pos_eq {a b i j : ℕ} (hb : b < 16) (hj : j < 16) :
    pos a b = pos i j ↔ a = i ∧ b = j := by
  change 16 * a + b = 16 * i + j ↔ _
  omega

structure State where
  m : ℕ
  edges : ℕ
  lo : ℕ
  mid : ℕ
  hi : ℕ
  prev : ℕ
  stop : ℕ

def remaining (s : State) (i : ℕ) : ℕ :=
  cond (s.lo.testBit i) (cond (s.mid.testBit i) (cond (s.hi.testBit i) 3 2) 1) 0

def blank (m : ℕ) : State := ⟨m, 0, below m, below m, below m, 0, 0⟩

def fresh (s : State) : State :=
  let b := mark s.m
  ⟨s.m + 1, s.edges, Nat.lor s.lo b, Nat.lor s.mid b, Nat.lor s.hi b, 0, 0⟩

def lower (a b x : ℕ) := Nat.lor (diff a x) (Nat.land b x)

def put (s : State) (u v t : ℕ) : State :=
  let pair := Nat.lor (mark u) (mark v)
  ⟨s.m, Nat.lor s.edges (link u v), Nat.land s.lo (lower s.lo s.mid pair), lower s.mid s.hi pair,
    diff s.hi pair, u, t⟩

def step (s : State) (u v : ℕ) : State :=
  put (cond (Nat.beq s.m v) (fresh s) s) u v (Nat.add v 1)

theorem put_count (s : State) (u v t i : ℕ) :
    remaining (put s u v t) i = if i = u ∨ i = v then remaining s i - 1 else remaining s i := by
  by_cases hx : i = u ∨ i = v
  · rw [if_pos hx]
    simp only [remaining, put, lower, bit_or, bit_diff, bit_and, bit_mark]
    rcases hx with rfl | rfl <;> cases s.lo.testBit i <;> cases s.mid.testBit i <;>
      cases s.hi.testBit i <;> simp
  · have hu : u ≠ i := fun e => hx (Or.inl e.symm)
    have hv : v ≠ i := fun e => hx (Or.inr e.symm)
    rw [if_neg hx]
    simp [remaining, put, lower, bit_diff, bit_mark, hu, hv]

theorem live_iff {s : State} {i : ℕ} :
    s.lo.testBit i = true ↔ 0 < remaining s i := by
  unfold remaining
  cases s.lo.testBit i <;> cases s.mid.testBit i <;> cases s.hi.testBit i <;> decide

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- An embedding of the partial graph together with its unused neighbour sets. -/
structure Realized (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : State)
    (f : ℕ → Fin n) (r : Fin n → Finset (Fin n)) : Prop where
  size : s.m ≤ 16
  inject : ∀ {i j}, i < s.m → j < s.m → f i = f j → i = j
  symm : ∀ {a b}, b ∈ r a → a ∈ r b
  sub : ∀ {a b}, b ∈ r a → G.Adj a b
  outside : ∀ {a}, (∀ i, i < s.m → f i ≠ a) → r a = G.neighborFinset a
  degree : ∀ {i}, i < s.m → remaining s i ≤ (r (f i)).card
  edge : ∀ {i j}, i < 16 → j < 16 → s.edges.testBit (pos i j) = true →
    i < s.m ∧ j < s.m ∧ G.Adj (f i) (f j)
  residual : ∀ {i j}, i < s.m → j < s.m →
    (f j ∈ r (f i) ↔ G.Adj (f i) (f j) ∧ s.edges.testBit (pos i j) = false)
  least : ∀ j, j < s.m → j < s.stop → f j ∉ r (f s.prev)

def Embeds (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : State) : Prop :=
  ∃ f r, Realized G s f r

variable {s : State} {f : ℕ → Fin n} {r : Fin n → Finset (Fin n)}

theorem start {m : ℕ} (hm : m ≤ 16) (mindeg : ∀ v, 3 ≤ G.degree v)
    (hinj : ∀ {i j}, i < m → j < m → f i = f j → i = j) :
    Realized G (blank m) f (fun a => G.neighborFinset a) := by
  refine ⟨hm, hinj, ?_, ?_, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro a b h
    exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  · intro a b h
    exact (G.mem_neighborFinset _ _).mp h
  · intro i hi
    change i < m at hi
    simpa [remaining, blank, bit_below, hi] using mindeg (f i)
  · intro i j _ _ h
    simp [blank] at h
  · intro i j _ _
    simp [blank]
  · intro j _ hj
    exact (Nat.not_lt_zero _ hj).elim

def consume (r : Fin n → Finset (Fin n)) (a b x : Fin n) :=
  if x = a then (r x).erase b else if x = b then (r x).erase a else r x

theorem mem_consume {a b x y : Fin n} (hab : a ≠ b) :
    y ∈ consume r a b x ↔ y ∈ r x ∧ ¬((a=x ∧ b=y) ∨ (b=x ∧ a=y)) := by
  unfold consume
  split_ifs <;> grind

theorem bit_link {u v i j : ℕ} (hu : u < 16) (hv : v < 16) (hj : j < 16) :
    (link u v).testBit (pos i j) = true ↔ (u=i ∧ v=j) ∨ (v=i ∧ u=j) := by
  rw [link, bit_or, bit_mark, bit_mark, Bool.or_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, pos_eq hv hj, pos_eq hu hj]

theorem put_real (w : Realized G s f r) {u v t : ℕ} (hu : u < s.m) (hv : v < s.m)
    (he : f v ∈ r (f u)) (hb : ∀ j, j < s.m → j < t → j ≠ v → f j ∉ r (f u)) :
    Realized G (put s u v t) f (consume r (f u) (f v)) := by
  have ha := w.sub he
  have hne := ha.ne
  have hu' := hu.trans_le w.size
  have hv' := hv.trans_le w.size
  have eq {i j : ℕ} (a : i < s.m) (b : j < s.m) : f i = f j ↔ i = j :=
    ⟨w.inject a b, congrArg f⟩
  refine ⟨w.size, w.inject, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    rw [mem_consume hne] at h ⊢
    exact ⟨w.symm h.1, by tauto⟩
  · intro a b h
    exact w.sub ((mem_consume hne).mp h).1
  · intro a h
    have e1 := (h u hu).symm
    have e2 := (h v hv).symm
    simp only [consume, if_neg e1, if_neg e2, w.outside h]
  · intro i hi
    change i < s.m at hi
    rw [put_count s u v t i]
    have hr := w.degree hi
    by_cases h : i = u
    · subst i
      simpa [consume, card_erase_of_mem he] using Nat.sub_le_sub_right hr 1
    by_cases e : i = v
    · subst i
      simpa [consume, hne.symm, card_erase_of_mem (w.symm he)] using Nat.sub_le_sub_right hr 1
    · simpa [consume, (eq hi hu).not.mpr h, (eq hi hv).not.mpr e, h, e] using hr
  · intro i j hi hj h
    simp only [put, bit_or, Bool.or_eq_true, bit_link hu' hv' hj] at h
    rcases h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact w.edge hi hj h
    · exact ⟨hu,hv,ha⟩
    · exact ⟨hv,hu,ha.symm⟩
  · intro i j hi hj
    change i < s.m at hi
    change j < s.m at hj
    rw [mem_consume hne, w.residual hi hj, eq hu hi, eq hv hj, eq hv hi, eq hu hj]
    have hl := bit_link (i := i) hu' hv' (hj.trans_le w.size)
    simp only [put, bit_or, Bool.or_eq_false_iff]
    simp only [← Bool.not_eq_true, hl]
    tauto
  · intro j hj hlt h
    have hx := (mem_consume hne).mp h
    exact hb j hj hlt (by rintro rfl; exact hx.2 (Or.inl ⟨rfl,rfl⟩)) hx.1

def extend (f : ℕ → Fin n) (m : ℕ) (b : Fin n) (i : ℕ) := if i = m then b else f i

theorem fresh_real (w : Realized G s f r) (mindeg : ∀ v, 3 ≤ G.degree v)
    {b : Fin n} (hb : ∀ j, j < s.m → f j ≠ b) (sz : s.m < 16) :
    Realized G (fresh s) (extend f s.m b) r := by
  have hstep {i : ℕ} (h : i < s.m) : extend f s.m b i = f i := if_neg h.ne
  have hnew : extend f s.m b s.m = b := if_pos rfl
  have hclean {i j : ℕ} (hi : i < s.m + 1) (hj : j < s.m + 1) (e : i = s.m ∨ j = s.m) :
      s.edges.testBit (pos i j) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨h1,h2,_⟩ := w.edge (by omega) (by omega) ht
    omega
  refine ⟨sz, ?_, w.symm, w.sub, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with b' | rfl
      · rw [hstep a, hstep b'] at h
        exact w.inject a b' h
      · rw [hstep a, hnew] at h
        exact (hb i a h).elim
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with b' | rfl
      · rw [hnew, hstep b'] at h
        exact (hb j b' h.symm).elim
      · rfl
  · intro a ha
    apply w.outside
    intro i hi
    rw [← hstep hi]
    exact ha i (Nat.lt_succ_of_lt hi)
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a | rfl
    · rw [hstep a]
      simpa [remaining, fresh, bit_mark, a.ne'] using w.degree a
    · rw [hnew, w.outside hb, card_neighborFinset_eq_degree]
      simpa [remaining, fresh, bit_mark] using mindeg b
  · intro i j hi hj ht
    obtain ⟨a,b',h⟩ := w.edge hi hj ht
    rw [hstep a, hstep b']
    exact ⟨Nat.lt_succ_of_lt a, Nat.lt_succ_of_lt b', h⟩
  · intro i j hi hj
    change i < s.m + 1 at hi
    change j < s.m + 1 at hj
    by_cases e : i = s.m ∨ j = s.m
    · have h := hclean hi hj e
      simp only [fresh, h, and_true]
      constructor
      · exact fun hz => w.sub hz
      · intro hz
        rcases e with rfl | rfl
        · rw [hnew] at hz ⊢
          rw [w.outside hb]
          exact (G.mem_neighborFinset _ _).mpr hz
        · rw [hnew] at hz ⊢
          apply w.symm
          rw [w.outside hb]
          exact (G.mem_neighborFinset _ _).mpr hz.symm
    · have a : i < s.m := by omega
      have b' : j < s.m := by omega
      rw [hstep a, hstep b']
      exact w.residual a b'
  · intro j _ hj
    exact (Nat.not_lt_zero _ hj).elim

/-- The mask initially allows all old labels, omitting loops, used edges
and neighbours that would violate the preceding minimum. It also permits
one representative of vertices not yet labelled. -/
def choices (s : State) (u : ℕ) : ℕ :=
  let old := below s.m
  let used := Nat.shiftRight s.edges (Nat.mul 16 u)
  let cutoff := cond (Nat.beq s.prev u) (below s.stop) 0
  let banned := Nat.lor (mark u) (Nat.lor used cutoff)
  Nat.lor (diff old banned) (cond (Nat.blt s.m 16) (mark s.m) 0)

theorem choices_old (w : Realized G s f r) {u v : ℕ}
    (hu : u < s.m) (hv : v < s.m) (he : f v ∈ r (f u)) :
    (choices s u).testBit v = true := by
  have ha := w.sub he
  have hn : u ≠ v := fun h => ha.ne (congrArg f h)
  have cut : (cond (Nat.beq s.prev u) (below s.stop) 0).testBit v = false := by
    cases e : Nat.beq s.prev u
    · simp
    · have hnot : ¬ v < s.stop := by
        intro h
        have hn1 := w.least v hv h
        rw [Nat.eq_of_beq_eq_true e] at hn1
        exact hn1 he
      simp [bit_below, hnot]
  have hu' : (Nat.shiftRight s.edges (Nat.mul 16 u)).testBit v = false := by
    change (s.edges >>> (16 * u)).testBit v = false
    rw [Nat.testBit_shiftRight]
    exact ((w.residual hu hv).mp he).2
  unfold choices
  dsimp only
  rw [bit_or, Bool.or_eq_true]
  left
  simp only [bit_diff, bit_below, bit_or, bit_mark, cut, hu',
    decide_eq_true hv, decide_eq_false hn]
  rfl

theorem more_room (w : Realized G s f r) (hn : n ≤ 16) {b : Fin n}
    (hb : ∀ j, j < s.m → f j ≠ b) : s.m < 16 := by
  have h : Function.Injective (fun i : Fin (s.m+1) => extend f s.m b i.val) := by
    intro i j he
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    change extend f s.m b i.val = extend f s.m b j.val at he
    unfold extend at he
    split_ifs at he with ei ej ej
    · exact ei.trans ej.symm
    · exact (hb j.val (by omega) he.symm).elim
    · exact (hb i.val (by omega) he).elim
    · exact w.inject (by omega) (by omega) he
  have hcard := Fintype.card_le_of_injective _ h
  simp only [Fintype.card_fin] at hcard
  omega

theorem choose_step (w : Realized G s f r) (hn : n ≤ 16) (mindeg : ∀ v, 3 ≤ G.degree v)
    {u : ℕ} (hu : u < s.m) (hl : s.lo.testBit u = true) :
    ∃ v, (choices s u).testBit v = true ∧ (v < s.m → G.Adj (f u) (f v)) ∧
      Embeds G (step s u v) := by
  let old := (range s.m).filter fun j => f j ∈ r (f u)
  by_cases ho : old.Nonempty
  · let v := old.min' ho
    have hv : v ∈ old := old.min'_mem ho
    obtain ⟨hm,he⟩ := mem_filter.mp hv
    have hv' := mem_range.mp hm
    refine ⟨v, choices_old w hu hv' he, fun _ => w.sub he, f, consume r (f u) (f v), ?_⟩
    have hne : Nat.beq s.m v = false := Bool.eq_false_iff.mpr fun h =>
      hv'.ne' (Nat.eq_of_beq_eq_true h)
    unfold step
    rw [hne, cond_false]
    apply put_real w hu hv' he
    intro j hj hlt hne' hjr
    have hle : v ≤ j := old.min'_le j (mem_filter.mpr ⟨mem_range.mpr hj,hjr⟩)
    change j < v + 1 at hlt
    omega
  · have hnone : ∀ j, j < s.m → f j ∉ r (f u) := fun j hj hr =>
      ho ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hr⟩⟩
    have hp : (r (f u)).Nonempty :=
      card_pos.mp ((live_iff.mp hl).trans_le (w.degree hu))
    obtain ⟨b,hb⟩ := hp
    have hout : ∀ j, j < s.m → f j ≠ b := by
      intro j hj he
      apply hnone j hj
      rw [he]
      exact hb
    have hs := more_room w hn hout
    refine ⟨s.m, ?_, fun h => (Nat.lt_irrefl _ h).elim, extend f s.m b,
      consume r (f u) b, ?_⟩
    · unfold choices
      dsimp only
      rw [bit_or, Bool.or_eq_true]
      right
      rw [Nat.blt_eq.mpr hs, cond_true, bit_mark]
      exact decide_eq_true rfl
    · have w' := fresh_real w mindeg hout hs
      have h1 : extend f s.m b u = f u := if_neg hu.ne
      have h2 : extend f s.m b s.m = b := if_pos rfl
      have hb' : extend f s.m b s.m ∈ r (extend f s.m b u) := by rwa [h1,h2]
      have h' := put_real w' (Nat.lt_succ_of_lt hu) (Nat.lt_succ_self s.m) (t := s.m+1) hb'
      unfold step
      have e : Nat.beq s.m s.m = true := by simp
      rw [e, cond_true]
      rw [h1,h2] at h'
      apply h'
      intro j _ hj he
      have hj' : j < s.m := by omega
      rw [show extend f s.m b j = f j from if_neg hj'.ne]
      exact hnone j hj'


/-- A bounded union over the bits of a mask. Only soundness is required. -/
def spread (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, b => cond (Nat.beq b 0) 0
      (Nat.lor (f b.log2) (spread f k (Nat.xor b (mark b.log2))))

theorem spread_sound {f : ℕ → ℕ} {b k v : ℕ} (h : (spread f k b).testBit v = true) :
    ∃ i, b.testBit i = true ∧ (f i).testBit v = true := by
  induction k generalizing b with
  | zero => simp [spread] at h
  | succ k ih =>
    rw [spread] at h
    cases e : Nat.beq b 0
    case true => simp [e] at h
    rw [e, cond_false, bit_or, Bool.or_eq_true] at h
    have hb : b ≠ 0 := fun hz => by simp [hz] at e
    have ht := Nat.testBit_log2 hb
    rcases h with h | h
    · exact ⟨_,ht,h⟩
    obtain ⟨i,hi,hf⟩ := ih h
    refine ⟨i, ?_, hf⟩
    change (b ^^^ mark b.log2).testBit i = true at hi
    rw [Nat.testBit_xor, bit_mark] at hi
    by_cases he : b.log2 = i
    · exact he ▸ ht
    · simpa [he] using hi

def nextMask (a u seen : ℕ) :=
  diff (Nat.land (Nat.shiftRight a (Nat.mul 16 u)) (below 16)) (Nat.lor seen (mark u))

/-- Endpoints of simple paths of length k+1 from u avoiding the seen set. -/
def reach (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, u, seen => cond (seen.testBit u) 0 (nextMask a u seen)
  | k+1, u, seen => cond (seen.testBit u) 0
      (spread (fun x => reach a k x (Nat.lor seen (mark u))) 16 (nextMask a u seen))

theorem next_sound (w : Realized G s f r) {u x seen : ℕ} (hu : u < s.m)
    (h : (nextMask s.edges u seen).testBit x = true) :
    x < s.m ∧ seen.testBit x = false ∧ u ≠ x ∧ G.Adj (f u) (f x) := by
  unfold nextMask at h
  rw [bit_diff, bit_or, bit_mark, bit_and] at h
  have ha : (Nat.shiftRight s.edges (Nat.mul 16 u)).testBit x = true ∧
      (below 16).testBit x = true ∧ seen.testBit x = false ∧ decide (u=x) = false := by
    revert h
    generalize (Nat.shiftRight s.edges (Nat.mul 16 u)).testBit x = b
    generalize (below 16).testBit x = c
    generalize seen.testBit x = d
    generalize decide (u=x) = e
    cases b <;> cases c <;> cases d <;> cases e <;> decide
  obtain ⟨he,hx,hseen,hne⟩ := ha
  rw [bit_below, decide_eq_true_eq] at hx
  change (s.edges >>> (16*u)).testBit x = true at he
  rw [Nat.testBit_shiftRight] at he
  obtain ⟨_,hx',hadj⟩ := w.edge (i:=u) (j:=x) (hu.trans_le w.size) hx he
  exact ⟨hx',hseen,of_decide_eq_false hne,hadj⟩

def SimplePath (G : SimpleGraph (Fin n)) (s : State) (f : ℕ → Fin n)
    (k u v seen : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, p 0 = u ∧ p k = v ∧
    (∀ i, i ≤ k → p i < s.m ∧ seen.testBit (p i) = false) ∧
    (∀ i j, i ≤ k → j ≤ k → p i = p j → i = j) ∧
    (∀ i, i < k → G.Adj (f (p i)) (f (p (i+1))))


theorem reach_sound (w : Realized G s f r) {k u v seen : ℕ} (hu : u < s.m)
    (hc : (reach s.edges k u seen).testBit v = true) :
    SimplePath G s f (k+1) u v seen := by
  induction k generalizing u seen with
  | zero =>
    rw [reach] at hc
    cases e : seen.testBit u
    case true => simp [e] at hc
    rw [e, cond_false] at hc
    obtain ⟨hv,hs,ne,ha⟩ := next_sound w hu hc
    refine ⟨(fun i => if i = 0 then u else v), rfl, rfl, ?_, ?_, ?_⟩
    · rintro (_|i) _
      · exact ⟨hu,e⟩
      · exact ⟨hv,hs⟩
    · intro i j hi hj he
      dsimp only at he
      split_ifs at he <;> omega
    · intro i hi
      have : i = 0 := by omega
      subst i
      exact ha
  | succ k ih =>
    rw [reach] at hc
    cases e : seen.testBit u
    case true => simp [e] at hc
    rw [e, cond_false] at hc
    obtain ⟨x,hx,ht⟩ := spread_sound hc
    obtain ⟨hx',_,_,ha⟩ := next_sound w hu hx
    obtain ⟨p,h0,hk,hmem,hinj,hadj⟩ := ih hx' ht
    have mem {i} (hi : i ≤ k+1) : p i < s.m ∧ seen.testBit (p i) = false ∧ u ≠ p i := by
      have hm := hmem i hi
      simpa only [bit_or, bit_mark, Bool.or_eq_false_iff, decide_eq_false_iff_not] using hm
    refine ⟨(fun i => match i with | 0 => u | j+1 => p j), rfl, hk, ?_, ?_, ?_⟩
    · rintro (_|i) hi
      · exact ⟨hu,e⟩
      · exact ⟨(mem (Nat.le_of_succ_le_succ hi)).1, (mem (Nat.le_of_succ_le_succ hi)).2.1⟩
    · rintro (_|i) (_|j) hi hj h
      · rfl
      · exact ((mem (Nat.le_of_succ_le_succ hj)).2.2 h).elim
      · exact ((mem (Nat.le_of_succ_le_succ hi)).2.2 h.symm).elim
      · exact congrArg Nat.succ (hinj i j (by omega) (by omega) h)
    · rintro (_|i) hi
      · change G.Adj (f u) (f (p 0))
        rwa [h0]
      · exact hadj i (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/818fd5a81e0e2b4848b2125e621a6a5e545b21f3/reductions/Erdos64.erdos_64.R2.lean (via LTS Wiki)
theorem cycle_of_succ {G : SimpleGraph (Fin n)} {l : ℕ} (p : Fin (l+2) → Fin n) (hinj : Function.Injective p)
    (hadj : ∀ i, G.Adj (p i) (p (i+1))) : cycleGraph (l+2) ⊑ G := by
  refine ⟨⟨⟨p,?_⟩,hinj⟩⟩
  intro i j h
  rcases cycleGraph_adj.mp h with h | h
  · have e : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    rw [e]
    exact (hadj j).symm
  · have e : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    rw [e]
    exact hadj i

theorem close_path (w : Realized G s f r) {k u v : ℕ} (hk : 2 ≤ k)
    (path : SimplePath G s f k u v 0) (edge : v < s.m → G.Adj (f u) (f v)) :
    cycleGraph (k+1) ⊑ G := by
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
  obtain ⟨p,h0,hk',hm,hinj,ha⟩ := path
  apply cycle_of_succ (fun i => f (p i.val))
  · intro i j he
    have hi := Nat.le_of_lt_succ i.isLt
    have hj := Nat.le_of_lt_succ j.isLt
    exact Fin.ext (hinj i.val j.val hi hj (w.inject (hm _ hi).1 (hm _ hj).1 he))
  · intro i
    rw [Fin.val_add_one]
    split
    next he =>
      subst i
      rw [Fin.val_last, hk', h0]
      apply Adj.symm
      exact edge (hk' ▸ (hm _ le_rfl).1)
    next he =>
      have h : i.val ≠ l + 1 := fun e => he (Fin.ext e)
      exact ha _ (by omega)


structure Conditions (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop where
  bound : n ≤ 16
  mindeg : ∀ v, 3 ≤ G.degree v
  noFour : ¬ cycleGraph 4 ⊑ G
  noEight : ¬ cycleGraph 8 ⊑ G

/-- Each 14-bit field gives a possible neighbour and the child row to check.
A zero child index ends the row. -/
def children (desc : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, z =>
      let v := Nat.land z 15
      let j := Nat.land (Nat.shiftRight z 4) 1023
      cond (Nat.beq j 0) 0
        (Nat.lor (cond (desc v j) (mark v) 0) (children desc h (Nat.shiftRight z 14)))

theorem children_sound {desc : ℕ → ℕ → Bool} {v z fuel : ℕ}
    (hd : ∀ j, desc v j = true → False)
    (h : (children desc fuel z).testBit v = true) : False := by
  induction fuel generalizing z with
  | zero => simp [children] at h
  | succ k ih =>
    rw [children] at h
    cases e : Nat.beq (Nat.land (Nat.shiftRight z 4) 1023) 0
    case true => rw [e, cond_true] at h; simp at h
    rw [e, cond_false, bit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · cases hc : desc (Nat.land z 15) (Nat.land (Nat.shiftRight z 4) 1023)
      · rw [hc, cond_false] at h; simp at h
      · rw [hc, cond_true, bit_mark, decide_eq_true_eq] at h
        rw [h] at hc
        exact hd _ hc
    · exact ih h

def same (s t : State) : Bool :=
  Nat.beq s.m t.m && Nat.beq s.edges t.edges && Nat.beq s.lo t.lo &&
  Nat.beq s.mid t.mid && Nat.beq s.hi t.hi && Nat.beq s.prev t.prev && Nat.beq s.stop t.stop

theorem same_eq {s t : State} (h : same s t = true) : s = t := by
  obtain ⟨m,a,b,c,d,e,f⟩ := s
  obtain ⟨m',a',b',c',d',e',f'⟩ := t
  simp only [same, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

/- Successful rows must cover *every* possible neighbour. Identical states
already excluded by earlier groups may be used, with strict index checking. -/
def node (s : State) (u z : ℕ) (desc : ℕ → ℕ → Bool) : Bool :=
  let opts := choices s u
  let banned := Nat.lor (reach s.edges 2 u 0) (reach s.edges 6 u 0)
  Nat.blt u s.m && s.lo.testBit u &&
    Nat.beq (Nat.land opts (Nat.lor banned (children desc 16 z))) opts

def search (roots : ℕ → State) (lo : ℕ) (rows : ℕ → ℕ) : ℕ → State → ℕ → Bool
  | 0, _, _ => false
  | k+1, s, i =>
      let u := Nat.land (rows i) 31
      let z := Nat.shiftRight (rows i) 5
      let j := Nat.land z 65535
      cond (Nat.beq u 31)
        (Nat.blt j lo && same s (roots j))
        (node s u z (fun v j => search roots lo rows k (step s u v) j))

def Excluded (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (roots : ℕ → State) (l : ℕ) : Prop :=
  ∀ i, i < l → ¬ Embeds G (roots i)

theorem node_sound (cfg : Conditions G) {desc : ℕ → ℕ → Bool} {u z : ℕ}
    (hd : ∀ v j, desc v j = true → ¬ Embeds G (step s u v))
    (h : node s u z desc = true) : ¬ Embeds G s := by
  rintro ⟨f,r,w⟩
  simp only [node, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨hu,hl⟩,hc⟩ := h
  obtain ⟨v,hv,he,hs⟩ := choose_step w cfg.bound cfg.mindeg hu hl
  have hh := congrArg (fun a : ℕ => a.testBit v) hc
  rw [bit_and, hv, Bool.true_and] at hh
  rw [bit_or, bit_or, Bool.or_eq_true, Bool.or_eq_true] at hh
  rcases hh with (h|h)|h
  · exact cfg.noFour (close_path w (by decide) (reach_sound w hu h) he)
  · exact cfg.noEight (close_path w (by decide) (reach_sound w hu h) he)
  · exact children_sound (fun j hj => hd v j hj hs) h

theorem search_sound (cfg : Conditions G) {roots : ℕ → State} {lo : ℕ}
    (hprior : Excluded G roots lo) (rows : ℕ → ℕ) (k : ℕ) (s : State) (i : ℕ)
    (hc : search roots lo rows k s i = true) : ¬ Embeds G s := by
  induction k generalizing s i with
  | zero => simp [search] at hc
  | succ k ih =>
    rw [search] at hc
    cases he : Nat.beq (Nat.land (rows i) 31) 31
    · rw [he, cond_false] at hc
      exact node_sound cfg (fun _ _ h => ih _ _ h) hc
    · rw [he, cond_true, Bool.and_eq_true, Nat.blt_eq] at hc
      rw [same_eq hc.2]
      exact hprior _ hc.1

theorem advance (cfg : Conditions G) {roots : ℕ → State} {lo : ℕ}
    (hprior : Excluded G roots lo) (rows : ℕ → ℕ)
    (hc : search roots lo rows 40 (roots lo) 0 = true) : Excluded G roots (lo+1) := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
  · exact hprior _ h
  · exact search_sound cfg hprior rows 40 _ _ hc

/-- Row offsets and payload are separate little-endian bit strings. -/
def unpack (off payload i : ℕ) : ℕ :=
  Nat.shiftRight payload (Nat.land (Nat.shiftRight off (Nat.mul 16 i)) 65535)

lemma common_unique {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {a b x y : Fin n} (hab : a ≠ b)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  by_contra hxy
  have hx : x ∈ (G.neighborFinset a) ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a x).mpr hax, (G.mem_neighborFinset b x).mpr hbx⟩
  have hy : y ∈ (G.neighborFinset a) ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr hay, (G.mem_neighborFinset b y).mpr hby⟩
  have htwo : 2 ≤ ((G.neighborFinset a) ∩ G.neighborFinset b).card := by
    have hsub : ({x, y} : Finset (Fin n)) ⊆ (G.neighborFinset a) ∩ G.neighborFinset b := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    simpa [hxy] using hc
  have hle := pair a b hab
  omega

lemma not_copy_four {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) :
    ¬ cycleGraph 4 ⊑ G := by
  rintro ⟨c⟩
  have h02 : c 0 ≠ c 2 := fun h => by have := c.injective h; revert this; decide
  have h13 : c 1 ≠ c 3 := fun h => by have := c.injective h; revert this; decide
  have a01 : G.Adj (c 0) (c 1) := c.toHom.map_adj (by decide)
  have a21 : G.Adj (c 2) (c 1) := c.toHom.map_adj (by decide)
  have a03 : G.Adj (c 0) (c 3) := c.toHom.map_adj (by decide)
  have a23 : G.Adj (c 2) (c 3) := c.toHom.map_adj (by decide)
  exact h13 (common_unique pair h02 a01 a21 a03 a23)


def roots (i : ℕ) : State :=
  (cond (Nat.blt i 71) (cond (Nat.blt i 35) (cond (Nat.blt i 17) (cond (Nat.blt i 8) (cond (Nat.blt i 4) (cond (Nat.blt i 2) (cond (Nat.blt i 1) ⟨13,0x1000800080004000400c04030200081008003100830045000e,7984,7968,0,4,13⟩ ⟨12,0x800080004000400c14030200080088003100830045000e,3888,3872,0,4,8⟩) (cond (Nat.blt i 3) ⟨12,0x800080004000400c04031200080048003100830045000e,3888,3872,0,4,7⟩ ⟨12,0x800080004000400c04030200080009003100830045001e,3888,3872,0,4,1⟩)) (cond (Nat.blt i 6) (cond (Nat.blt i 5) ⟨12,0x800080004000400c04030200180028003100830045000e,3888,3840,0,4,6⟩ ⟨11,0x80004000400404030200080008003100830045000e,1968,1840,0,7,11⟩) (cond (Nat.blt i 7) ⟨10,0xc000400204030200080008003100830045000e,944,304,0,7,10⟩ ⟨10,0x4000c00104030200080008003100830045000e,944,560,0,7,9⟩))) (cond (Nat.blt i 12) (cond (Nat.blt i 10) (cond (Nat.blt i 9) ⟨9,0x400004010200080008003100830045000e,496,432,0,6,9⟩ ⟨8,0x4002200480008003100830045000e,240,144,0,6,6⟩) (cond (Nat.blt i 11) ⟨13,0x1000800080004000400c08030200041004008300310049000e,7984,7968,0,4,13⟩ ⟨12,0x800080004000400c18030200040084008300310049000e,3888,3872,0,4,8⟩)) (cond (Nat.blt i 14) (cond (Nat.blt i 13) ⟨12,0x800080004000400c08031200040044008300310049000e,3888,3872,0,4,7⟩ ⟨12,0x800080004000400c08030200040005008300310049001e,3888,3872,0,4,1⟩) (cond (Nat.blt i 15) ⟨12,0x800080004000400c08030200140024008300310049000e,3888,3840,0,4,6⟩ (cond (Nat.blt i 16) ⟨11,0x80004000400408030200040004008300310049000e,1968,1840,0,7,11⟩ ⟨10,0xc000400208030200040004008300310049000e,944,304,0,7,10⟩))))) (cond (Nat.blt i 26) (cond (Nat.blt i 21) (cond (Nat.blt i 19) (cond (Nat.blt i 18) ⟨10,0x4000c00108030200040004008300310049000e,944,560,0,7,9⟩ ⟨9,0x400008010200040004008300310049000e,496,432,0,6,9⟩) (cond (Nat.blt i 20) ⟨8,0x8002200440004008300310049000e,240,144,0,6,6⟩ ⟨14,0x2000100010010001000604000800082002180200c101030035000e,16096,16064,0,5,14⟩)) (cond (Nat.blt i 23) (cond (Nat.blt i 22) ⟨12,0x10010001000604000800080002080200c101030035000e,3824,3808,0,4,12⟩ ⟨11,0x10001000604000800080012002200c101030035000e,1776,1728,0,4,6⟩) (cond (Nat.blt i 24) ⟨11,0x11001000604000800080002040200c101030035000e,1776,736,0,4,11⟩ (cond (Nat.blt i 25) ⟨11,0x10001100604000800080002020200c101030035000e,1776,1248,0,4,10⟩ ⟨10,0x1000204000800080002000200c101030035000e,1008,752,0,8,10⟩)))) (cond (Nat.blt i 30) (cond (Nat.blt i 28) (cond (Nat.blt i 27) ⟨9,0x84010800080002000200c101030035000e,496,112,0,8,8⟩ ⟨13,0x1000800080004000400c08030400021002008500490031000e,7984,7968,0,4,13⟩) (cond (Nat.blt i 29) ⟨12,0x800080004000400c18030400020082008500490031000e,3888,3872,0,4,8⟩ ⟨12,0x800080004000400c08031400020042008500490031000e,3888,3872,0,4,7⟩)) (cond (Nat.blt i 32) (cond (Nat.blt i 31) ⟨12,0x800080004000400c08030400020003008500490031001e,3888,3872,0,4,1⟩ ⟨12,0x800080004000400c08030400120022008500490031000e,3888,3840,0,4,6⟩) (cond (Nat.blt i 33) ⟨11,0x80004000400408030400020002008500490031000e,1968,1840,0,7,11⟩ (cond (Nat.blt i 34) ⟨10,0xc000400208030400020002008500490031000e,944,304,0,7,10⟩ ⟨10,0x4000c00108030400020002008500490031000e,944,560,0,7,9⟩)))))) (cond (Nat.blt i 53) (cond (Nat.blt i 44) (cond (Nat.blt i 39) (cond (Nat.blt i 37) (cond (Nat.blt i 36) ⟨9,0x400008010400020002008500490031000e,496,432,0,6,9⟩ ⟨8,0x8002400420002008500490031000e,240,144,0,6,6⟩) (cond (Nat.blt i 38) ⟨14,0x20001000100100010006080004000420021802010300c10039000e,16096,16064,0,5,14⟩ ⟨12,0x100100010006080004000400020802010300c10039000e,3824,3808,0,4,12⟩)) (cond (Nat.blt i 41) (cond (Nat.blt i 40) ⟨11,0x100010006080004000400120022010300c10039000e,1776,1728,0,4,6⟩ ⟨11,0x110010006080004000400020402010300c10039000e,1776,736,0,4,11⟩) (cond (Nat.blt i 42) ⟨11,0x100011006080004000400020202010300c10039000e,1776,1248,0,4,10⟩ (cond (Nat.blt i 43) ⟨10,0x10002080004000400020002010300c10039000e,1008,752,0,8,10⟩ ⟨9,0x880104000400020002010300c10039000e,496,112,0,8,8⟩)))) (cond (Nat.blt i 48) (cond (Nat.blt i 46) (cond (Nat.blt i 45) ⟨14,0x80004000400100010006082004180400020002010500c90031000e,16048,15920,0,7,14⟩ ⟨13,0x4000400100010006080044188400020002010500c90031000e,7856,7728,0,7,7⟩) (cond (Nat.blt i 47) ⟨12,0x400100010006080004080400020002010500c90031000e,3824,3760,0,6,12⟩ ⟨11,0x100010006080044008400020002010500c90031000e,1776,1584,0,6,8⟩)) (cond (Nat.blt i 50) (cond (Nat.blt i 49) ⟨11,0x100010006080004002400420002010500c90031000e,1776,1680,0,6,6⟩ ⟨11,0x100010006080004001400020042010500c90031000e,1776,1696,0,6,5⟩) (cond (Nat.blt i 51) ⟨10,0x10002080004000400020002010500c90031000e,1008,752,0,8,10⟩ (cond (Nat.blt i 52) ⟨9,0x280004000401020002010500c90031000e,496,208,0,8,6⟩ ⟨14,0x400002000202010000800080004000418020403030100c10031001e,16320,15296,0,10,14⟩))))) (cond (Nat.blt i 62) (cond (Nat.blt i 57) (cond (Nat.blt i 55) (cond (Nat.blt i 54) ⟨13,0x2000200090000800080404000418020403030100c10031001e,8128,6976,0,10,8⟩ ⟨12,0x200010000800080004000408020403030100c10031001e,4064,4032,0,5,12⟩) (cond (Nat.blt i 56) ⟨11,0x10000800080024000400820403030100c10031001e,2016,1856,0,5,8⟩ ⟨11,0x10000800080004002400420403030100c10031001e,2016,1920,0,5,7⟩)) (cond (Nat.blt i 59) (cond (Nat.blt i 58) ⟨13,0x40000201010000800080004000408120422030100c10031000e,8128,7104,0,10,13⟩ ⟨12,0x200018000800080004000408120422070100c10031000e,4032,3008,0,10,4⟩) (cond (Nat.blt i 60) ⟨12,0x200014000800080004000408120422030104c10031000e,4032,3008,0,10,3⟩ (cond (Nat.blt i 61) ⟨12,0x200010000800080004000408120422030100c10031000e,4032,4032,0,5,12⟩ ⟨11,0x10002800080004000402120422030100c10031000e,1984,1472,0,5,10⟩)))) (cond (Nat.blt i 66) (cond (Nat.blt i 64) (cond (Nat.blt i 63) ⟨11,0x10000800280004000401120422030100c10031000e,1984,1728,0,5,9⟩ ⟨11,0x10000800080004000400120422030100c10031000e,2016,1984,0,4,11⟩) (cond (Nat.blt i 65) ⟨10,0x1800080004000400120222030100c10031000e,992,448,0,4,10⟩ ⟨10,0x800180004000400120122030100c10031000e,992,704,0,4,9⟩)) (cond (Nat.blt i 68) (cond (Nat.blt i 67) ⟨10,0x8000800140004001200a2030100c10031000e,992,832,0,4,8⟩ ⟨14,0x80002000200010000800082004001418020442030100c10031000e,16320,16128,0,7,14⟩) (cond (Nat.blt i 69) ⟨13,0x2000200010000800080024001418820442030100c10031000e,8128,7936,0,7,6⟩ (cond (Nat.blt i 70) ⟨12,0x200010000800080004001408020442030100c10031000e,4064,3968,0,5,12⟩ ⟨11,0x10000800080024001400820442030100c10031000e,2016,1792,0,5,8⟩))))))) (cond (Nat.blt i 106) (cond (Nat.blt i 88) (cond (Nat.blt i 79) (cond (Nat.blt i 75) (cond (Nat.blt i 73) (cond (Nat.blt i 72) ⟨11,0x10000800080004001400020442030100c10031000e,2016,1952,0,4,11⟩ ⟨10,0x1800080004001400020242030100c10031000e,992,416,0,4,10⟩) (cond (Nat.blt i 74) ⟨14,0x40002000200010000800080014200418020482030100c10031000e,16320,16128,0,6,14⟩ ⟨13,0x2000200010000800080014002418420482030100c10031000e,8128,7936,0,6,6⟩)) (cond (Nat.blt i 77) (cond (Nat.blt i 76) ⟨12,0x200010000800080014000408020482030100c10031000e,4064,3904,0,5,12⟩ ⟨11,0x10000800080014002400420482030100c10031000e,2016,1792,0,5,7⟩) (cond (Nat.blt i 78) ⟨11,0x10000800080014000400020482030100c10031000e,2016,1888,0,4,11⟩ ⟨10,0x1800080014000400020282030100c10031000e,992,352,0,4,10⟩))) (cond (Nat.blt i 83) (cond (Nat.blt i 81) (cond (Nat.blt i 80) ⟨14,0x200002000200010200800180004000418020502030100c10031000e,16320,15552,0,9,14⟩ ⟨13,0x200020001000280018000400041a020502030100c10031000e,8128,7360,0,9,6⟩) (cond (Nat.blt i 82) ⟨12,0x200010000800180004000408020502030100c10031000e,4064,3776,0,5,12⟩ ⟨11,0x10002800180004000402020502030100c10031000e,2016,1216,0,5,10⟩)) (cond (Nat.blt i 85) (cond (Nat.blt i 84) ⟨14,0x100002000200010001820080004000418020602030100c10031000e,16320,15552,0,8,14⟩ ⟨13,0x2000200010001800280004000419020602030100c10031000e,8128,7360,0,8,6⟩) (cond (Nat.blt i 86) ⟨12,0x200010001800080004000408020602030100c10031000e,4064,3520,0,5,12⟩ (cond (Nat.blt i 87) ⟨11,0x10001800280004000401020602030100c10031000e,2016,1216,0,5,9⟩ ⟨14,0x1000202000100010000800080004000410030c02030100c10031002e,16320,12224,0,12,14⟩))))) (cond (Nat.blt i 97) (cond (Nat.blt i 92) (cond (Nat.blt i 90) (cond (Nat.blt i 89) ⟨13,0xa000100010000800081004000410030c02030100c10031002e,8128,3904,0,12,8⟩ ⟨13,0x2800100010000800080004000410120c22130100c10031000e,8128,4032,0,12,4⟩) (cond (Nat.blt i 91) ⟨13,0x2400100010000800080004000410120c22030110c10031000e,8128,4032,0,12,3⟩ ⟨13,0x2000100010000800080004000410120c22030100c10031000e,8128,8128,0,5,13⟩)) (cond (Nat.blt i 94) (cond (Nat.blt i 93) ⟨12,0x100010002800080004000402120c22030100c10031000e,4032,3520,0,5,10⟩ ⟨12,0x100010000800280004000401120c22030100c10031000e,4032,3776,0,5,9⟩) (cond (Nat.blt i 95) ⟨14,0x80002000100010000800082004002410420c02030100c10031000e,16320,16128,0,7,14⟩ (cond (Nat.blt i 96) ⟨13,0x2000100010000800080014002410420c82030100c10031000e,8128,7936,0,7,5⟩ ⟨13,0x2000100010000800080004002410420c02030100c10031000e,8128,8064,0,5,13⟩)))) (cond (Nat.blt i 101) (cond (Nat.blt i 99) (cond (Nat.blt i 98) ⟨12,0x100010002800080004002402420c02030100c10031000e,4032,3456,0,5,10⟩ ⟨14,0x40002000100010000800080024200410820c02030100c10031000e,16320,16128,0,6,14⟩) (cond (Nat.blt i 100) ⟨13,0x2000100010000800080024001410820c42030100c10031000e,8128,7936,0,6,5⟩ ⟨13,0x2000100010000800080024000410820c02030100c10031000e,8128,8000,0,5,13⟩)) (cond (Nat.blt i 103) (cond (Nat.blt i 102) ⟨12,0x100010002800080024000402820c02030100c10031000e,4032,3392,0,5,10⟩ ⟨14,0x200002000100010200800280004000411020c02030100c10031000e,16320,15552,0,9,14⟩) (cond (Nat.blt i 104) ⟨13,0x2000100010001800280004000411020e02030100c10031000e,8128,7360,0,9,5⟩ (cond (Nat.blt i 105) ⟨14,0x100002000100010002820080004000412020c02030100c10031000e,16320,15552,0,8,14⟩ ⟨13,0x2000100010002800180004000412020d02030100c10031000e,8128,7360,0,8,5⟩)))))) (cond (Nat.blt i 124) (cond (Nat.blt i 115) (cond (Nat.blt i 110) (cond (Nat.blt i 108) (cond (Nat.blt i 107) ⟨15,0x400020002000100010000800080004400530020c02030100c10031004e,32640,32640,0,6,15⟩ ⟨14,0x20002000100010000800080005001430020c42030100c10031008e,16320,16128,0,7,1⟩) (cond (Nat.blt i 109) ⟨14,0x20002000100010000800080005002430420c02030100c10031008e,16320,16128,0,7,1⟩ ⟨15,0x400020002000100010000800080044408430020c02030100c10031000e,32640,32512,0,6,15⟩)) (cond (Nat.blt i 112) (cond (Nat.blt i 111) ⟨15,0x400020002000100050000800080004440430020c02030100c10031000e,32640,31616,0,6,15⟩ ⟨15,0x400020002000500010000800080004480430020c02030100c10031000e,32640,30592,0,6,15⟩) (cond (Nat.blt i 113) ⟨16,0x4000400020002000900010000800080804c00430020c02030100c10031000e,65408,63232,0,7,12⟩ (cond (Nat.blt i 114) ⟨16,0x4000400020002000100090000800080404c00430020c02030100c10031000e,65408,64256,0,7,11⟩ ⟨15,0x400020002000100010000800080004400430020c02030100c10031000e,32704,32640,0,6,15⟩)))) (cond (Nat.blt i 119) (cond (Nat.blt i 117) (cond (Nat.blt i 116) ⟨14,0x20002000100010004800080004020430020c02030100c10031000e,16320,15744,0,6,10⟩ ⟨14,0x20002000100010000800480004010430020c02030100c10031000e,16320,16000,0,6,9⟩) (cond (Nat.blt i 118) ⟨14,0x20002000100010000800080004000530020c02030100c10031004e,16320,16256,0,6,1⟩ ⟨14,0x20002000100010000800080004002430420c02030100c10031000e,16320,16256,0,6,6⟩)) (cond (Nat.blt i 121) (cond (Nat.blt i 120) ⟨14,0x20002000100010000800080004001430020c42030100c10031000e,16320,16256,0,6,5⟩ ⟨14,0x20002000100010000800080044008430020c02030100c10031000e,16320,16128,0,6,8⟩) (cond (Nat.blt i 122) ⟨14,0x20002000500010000800080004080430020c02030100c10031000e,16320,14208,0,6,12⟩ (cond (Nat.blt i 123) ⟨14,0x20002000100050000800080004040430020c02030100c10031000e,16320,15232,0,6,11⟩ ⟨13,0x2000100010000800080004000410020c02030100c10031000e,8160,8128,0,5,13⟩))))) (cond (Nat.blt i 133) (cond (Nat.blt i 128) (cond (Nat.blt i 126) (cond (Nat.blt i 125) ⟨12,0x100010000800080004000400030c02030100c10031002e,4064,4032,0,5,1⟩ ⟨12,0x100010000800080004000400120c22030100c10031000e,4064,4032,0,5,5⟩) (cond (Nat.blt i 127) ⟨12,0x100010002800080004000402020c02030100c10031000e,4064,3520,0,5,10⟩ ⟨12,0x100010000800280004000401020c02030100c10031000e,4064,3776,0,5,9⟩)) (cond (Nat.blt i 130) (cond (Nat.blt i 129) ⟨12,0x100010000800080024000400820c02030100c10031000e,4064,3904,0,5,8⟩ ⟨10,0x1800080004000400020202030100c10031000e,1008,480,0,4,10⟩) (cond (Nat.blt i 131) ⟨10,0x800180004000400020102030100c10031000e,1008,736,0,4,9⟩ (cond (Nat.blt i 132) ⟨10,0x800080004000400020003030100c10031001e,1008,992,0,4,1⟩ ⟨10,0x800080014000400020082030100c10031000e,1008,864,0,4,8⟩)))) (cond (Nat.blt i 137) (cond (Nat.blt i 135) (cond (Nat.blt i 134) ⟨10,0x800080004001400020042030100c10031000e,1008,928,0,4,7⟩ ⟨10,0x800080004000400120022030100c10031000e,1008,960,0,4,6⟩) (cond (Nat.blt i 136) ⟨8,0x4000400020002000500c90031000e,248,240,0,3,3⟩ ⟨9,0x80004000400020002010100c10031000e,504,496,0,3,9⟩)) (cond (Nat.blt i 139) (cond (Nat.blt i 138) ⟨7,0x400020002000100410031000e,124,120,0,2,7⟩ ⟨6,0x20002000500090031000e,60,48,0,2,4⟩) (cond (Nat.blt i 140) ⟨5,0x2000100010011000e,30,28,0,1,5⟩ (cond (Nat.blt i 141) ⟨4,0x300010009000e,14,4,0,1,4⟩ ⟨1,0x0,1,1,1,0,0⟩))))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
section

def part0 := unpack 0x10c210af109c1089105a1039102610130fe40fd10fbe0f8f0f600f4d0f2c0f190ef80ec90eb60e950e820e610e320dcb0daa0d970d840d630d500d3d0d0e0ced0cb00c8f0c7c0c690c480c270c140bf30bd20b950b740b610b4e0b2d0b0c0af90ad80ab70a7a0a670a540a410a0409e309c209930980096d093e092b091808e908ba08990886087308520823080207ef07dc07bb078c076b072e071b070806e706d406b30692067f066c063d062a060905da058f057c05690548051904f804e504c404a30490046f044e041f03e203cf03bc039b0388036703460333032002f102de02bd028e02430230021d01fc01cd01ac01990178015701440123010200d3009600210000
  0x340006800050000a000101e3ff140001f9da00020000480003e48f62800010000240001e64785400003d38eecd0000a0000eae50000a0000e6e5000074c1c9da000140001c18a000140001b98a0000df836b3400020b08171f587631c486c16800035fb000070000d000068f7000050000a0000cc4328b4000193dc0000d3e33a8c60e000062e60000d0000a0000be2e00005ef68000a00005cb500002dfb4000183c5d21685a0000b3cc0001a0002000015a500000abed0000a0000a64e000052f680002bf8a84288b40004000080001000009f627509b2800004cf2800025f1400014384a7600008000120000912238a000040000900004591115000008ce21b3000010bda00038000780001ffb8000103c3e5700001ef3400070000f00003af700001df872ae000038e6800020f07841b8b400070000f000034f70000d00003272800018fb800068000d00002fe0b9ca000340000b3da00005be15ab80000d7c3350c102a27000050001c00004fee000028f099ca00004bcd0001a0000462d000022f280005000020f680000ff3400008781e72800014f049a0ebb000070000f00001af70000d0000186280000bfb800068000d000015e0518a0003400004bda000027e08ab800006fc19505901017000050001c00001bee00000ef0318a000017cd0001a0000124d000008f280005000006f6800002f3400001f80462800007f015a01b300001ab861d161c4960d8c1c200858000003a4

theorem cut0 (cfg : Conditions G) : Excluded G roots 1 :=
  advance (lo := 0) cfg (fun _ h => (Nat.not_lt_zero _ h).elim) part0 (by decide +kernel)

def part1 := unpack 0xb580b450b320b1f0afe0ab30a920a7f0a6c0a4b0a380a1709da09b909a609930972095f093e090108e008cd08ba08a70894085708360823081007fd07c0079f0762074f072e070d06ec06bd06720651063e062b0618060505e405990578056505440523051004ef04ce04910470044f043c0429040803f503d40397038403630342032102f202d102b0029d028a027702640227020601f301e001cd0190016f0132011f00fe00dd00bc008d006c004b0000
  0x50000a00014000280002ab10000162c57a15905402800029fa400070000f000050f70000f00004ef7000028f89e42683800013392000140005000024fa80005800023fac00012bc48b11a8a00008bc90001c0003000078000d000042f1074406600001ffb800068000f0001800007be1e6076cd00003af7000021f87da1ce38000500001bda80000dbca00006bc5000038e0d1120000a5c25c0888198a40000cb50000140002800050000a00005ac4000030b0be82e40b00a000057ec0001c000053ee000028e60000e000026f7000012f300000ab827209018000047a9000022c4000050001400003fea0001600003beb000020f07ac1ca28000a00001ab500000cf940000638a000037c0b8a000005b5200002b890001c0003000078000d000012f04741066000007fb800068000f0001800001be066016cd00000af7000009f81da04e380005000003da800001bca00000bc5000008e01110000007a9000002c4800018e04320a200228

theorem cut1 (cfg : Conditions G) : Excluded G roots 2 :=
  advance (lo := 1) cfg (cut0 cfg) part1 (by decide +kernel)

def part2 := unpack 0xb580b450b320b1f0afe0ab30a920a7f0a6c0a4b0a380a1709da09b909a609930972095f093e090108e008cd08ba08a70894085708360823081007fd07c0079f0762074f072e070d06ec06bd06720651063e062b0618060505e405990578056505440523051004ef04ce04910470044f043c0429040803f503d40397038403630342032102f202d102b0029d028a027702640227020601f301e001cd0190016f0132011f00fe00dd00bc008d006c004b0000
  0x50000a00014000280002ab90000162457815905402800029fac00070000f000050f70000f00004ef7000028f89e22683800013396000140004000024fa00004800023fa400012bc48911a0a00008bcb0001c0003000078000d000042f1074407600001ffb800068000f0001800007be1e6076ed00003af7000021f87da1ce38000400001bca00000dbca00006bc5000038e0d1160000a5c25d08881992c0000cb54000140002800050000a00005ae400003090be02e40b00a000057ec0001c000053ee000028e60000e000026f7000012f300000ab827109018000047ab000022c5000050001000003fe80001200003be9000020f07a41c828000800001a9400000cf940000638a000037c0b92800005b5600002b8b0001c0003000078000d000012f04741076000007fb800068000f0001800001be066016ed00000af7000009f81da04e380004000003ca000001bca00000bc5000008e01114000007ab000002c5800018e04360a20024a

theorem cut2 (cfg : Conditions G) : Excluded G roots 3 :=
  advance (lo := 2) cfg (cut1 cfg) part2 (by decide +kernel)

def part3 := unpack 0x79b078807750762071706f606e306d006a10680065f064c062b060a05f705e405c3059405730560054d052c04fd04dc04830462044f043c041b040803e703aa0389037603550334031302e402c302b0029d027c02690248020b01ea01d701b60195017401450132011f00fe00cf00ae008d006c003d0000
  0x68000d0001a000340000ef03a30e48381680001bfb000070000e00003540d01c000067ed000032e60000c000030f6800017f3400068000e00002cf7000016f8562d00002ae60000d0001c00004fee000028f0989a00004bcc000036e0c742e30a482416000011e94000400009000020f40000900001ef4800010f83f20e8a0000073980001000006bda000033cd000018d600000de82e2c000016c28000800008000027e800012000023e9000014f04a41044000007f300002000006fb40000339a000017ac00000ed02898000200007800003fa0000023c0694000002f300000135800000784000009c009ca00004580ab802c5

theorem cut3 (cfg : Conditions G) : Excluded G roots 4 :=
  advance (lo := 3) cfg (cut2 cfg) part3 (by decide +kernel)

def part4 := unpack 0x6b406a10680066d065a063905ee05db05c805a70578056505520531050204c504a404910470044f042e040d03ec03d903b8039703760355033402f702e402d102b002810260024d022c020b01ea01bb019a0187017401530124010300f000cf00ae008d005e003d0000
  0xd0001c000067ed0001a0003c0000c35e000069e19706281783400050000f00002cf5000016f8576a000100003c0000a3d0000053e13ca00000bbc2a70998a00004bcc000140000476a00002272800010fb40000839a00003fac0001000003b2800001c6280000dfb400006b9a000033ac000024d078818160000b0001e00002beb000016f05296000027ca00016000023ed000010e6800007ea800004b40eb5000006e1400048000f00000af4800005f81309000008e400009000006f6800002f340000135000000fa01ca000000b0a00002f8063802c4

theorem cut4 (cfg : Conditions G) : Excluded G roots 5 :=
  advance (lo := 4) cfg (cut3 cfg) part4 (by decide +kernel)

def part5 := unpack 0x15f215df15cc15b915a6155b15481535152214f314d214bf14ac147d145c141f140c13f913d813a9139613831362133312e812c712b412a112721251123e121d11fc11cd11ac1199117811571136111510d810b710a41091107e106b1020100d0ffa0fe70fb80f970f840f710f420f210ee40ed10ebe0e9d0e6e0e5b0e480e270df80dad0d8c0d790d660d370d160d030ce20cc10c920c710c5e0c3d0c1c0bfb0bda0b9d0b7c0b690b560b430b300ae50ad20abf0aac0a7d0a5c0a490a360a0709e609a909960983096209330920090d08ec08bd08720851083e081d07fc07db07ba07a70794076507440731071006ef06c0069f06620641062e061b060805f505aa05970584057105420521050e04fb04cc04ab046e045b0448042703f803e503d203b1038203370316030302e202c102a0027f026c0259022a020901f601d501b4018501640127010600f100dc00c700b200210000
  0x7c00040000800010000240002a68a8929d4a61400005000120002800028e8a294000050f9400048000a00009fa27a5000013be50000a4f28389cd28000a0001e000133ea00009af2615400014000500004afa800025bc9472800052f936c4b99264b000092e60000d0001a00012084793400023bca00014000233da000117cd00008de22a8a000113ac0001e00010eaf000086f6000042f2800021354000123a4411062c000082c2000080001000020000480004058ff23f28fa280000a00024000580003d58f328000078f280009000160000ed63aca00001d3ca0000f7e3bf0e7a5000160003c0001c3d60000e3e37aac00028000b00006cf5800036f8d6e500007cf1c986e31a8940000d3cc0001a0003400019d06626800032f940002800031fb400018b9a0000c9c30d94000183580003c0001795e0000bbec00005ce580002deac0001a345f2168580000b384000100002000040000f000057b15a8555150d00001400050000b000051b1429000009fe5000140002c000136c4ca4000025f9400014bc4ee12b4a000200007800023fa0000123c46540000500010000087e8000044f1098a0000a7e24b88a6208a4000103980003c0000f95e00007bec00003ce400001dea000068000d00003940e05a00006fe50000a00006bed000034e680001b706705000032d600001fe8744188b00000c308000240004800090001e00005d616d058a159a400028000a00016000051613d2400009bca000280005800012584749000022f2800014f84bc10e9400048000f00001ef480000ff83aa90000a0002400006bd2000037e0cb140000abc207070c181400000bf30000780000aabc000053d8000027c9000012d48000d0001a0000208078b400003bca00014000033da000017cd00000de02a4a000013ac000016d04480816000003e100007e0005f0004f8001fc0002ab081b16282f901a005701180350080800000367

theorem cut5 (cfg : Conditions G) : Excluded G roots 6 :=
  advance (lo := 5) cfg (cut4 cfg) part5 (by decide +kernel)

def part6 := unpack 0x11881175115411411120110d10fa10d910aa105f103e102b100a0fe90fd60fb50f940f650f440f310f1e0f0b0eea0ead0e8c0e790e580e370e240e030de20da50d840d710d5e0d4b0d0e0ced0cda0cc70ca60c930c720c5f0c3e0c1d0bd20bb10b9e0b8b0b6a0b570b360b230b020ae10a960a750a380a250a0409e309c20993094809270914090108e008b10890087d085c083b081a07eb07ca07a9079607830762074f072e071b070806e706b8066d064c0639061805f705d605b505a205810560053f051e04e104c0049f048c047904660429040803f503e203c103ae038d037a0359033802ed02cc02b902a6028502720251023e021d01fc01b1019001530140011f00fe00dd00ae008d006c00210000
  0x80001e00010fe80001400010bea000140003c00020bd4000107e40c28000223c86a2124801400003ff14000500003ec280001f3d0000380001ebdc0000f3c800007be1e2900000efa500010000280005000039c280001d687491c8500000e3ed0001c0000dfee00006ee68000e00006cf7000035f340001c386d21a85a0000d3a500010000280004800033d0cd2328a0000193da000200007800030fa0000500002ffa8000780002ec28000173d20000c5e3050bd22d8a000016b9a00020000780002bfa0000500002afa80007800029c2800014bd20000b1e2b50a92288a00001439a0000c7c2ce09f6d0001000009bea00004ce5000025ea000013b44a9280003f68ed234209205000048c20000a0001e00008bea000046f11214000087c800008000083ed000040e680001fea000010b43ea400001ee140000f2ca00020000480001cfa0000500001bfa8000500009000034f500001af8670a00003af0e283690c850000063cb0001800005e4c00002ef6800016f340000b356000300000a858000053ed000028e6800013eac0000c342b20985600004b85000024b200008000140002400008a82190805000003fed000100003c000073d00002800006bd40003c0000621400002fe900001df06e81990585000002bcd000100003c00004bd000028000043d40003c00003a1400001be9000013f04680f903050000017cd00001ee05300ab680008000008f5000003f2800001b50000013a02c900000130a00000765000047b0ee42350080800000347

theorem cut6 (cfg : Conditions G) : Excluded G roots 7 :=
  advance (lo := 6) cfg (cut5 cfg) part6 (by decide +kernel)

def part7 := unpack 0x11881175115411411120110d10fa10d910aa105f103e102b100a0fe90fd60fb50f940f650f440f310f1e0f0b0eea0ead0e8c0e790e580e370e240e030de20da50d840d710d5e0d4b0d0e0ced0cda0cc70ca60c930c720c5f0c3e0c1d0bd20bb10b9e0b8b0b6a0b570b360b230b020ae10a960a750a380a250a0409e309c20993094809270914090108e008b10890087d085c083b081a07eb07ca07a9079607830762074f072e071b070806e706b8066d064c0639061805f705d605b505a205810560053f051e04e104c0049f048c047904660429040803f503e203c103ae038d037a0359033802ed02cc02b902a6028502720251023e021d01fc01b1019001530140011f00fe00dd00ae008d006c00210000
  0x90001e00010fe90001400010bea000140003c00020bd4000107e40ca8000223c86a2120801480003ff14000500003eca80001f3d2000380001ebdc0000f3c900007be1e2920000efa500012000280005000039ca80001d687481c8520000e3ed0001c0000dfee00006ee68000e00006cf7000035f340001c386d21a85a0000d3a500012000280004000033d0cd0328a4000193da000240007800030fa4000500002ffa8000780002eca8000173d00000c5e3050bd02d8a400016b9a00024000780002bfa4000500002afa80007800029ca800014bd00000b1e2b50a90288a40001439a0000c7c2ce09f6d0001200009bea00004ce5000025ea400013b44a8280003f68ed034209205000048c20000a0001e00008bea000046f11254000087c900008000083ed000040e680001fea400010b43ea480001ee140000f2ca00024000400001cfa4000500001bfa8000500008000034f500001af8672a00003af0e283680c852000063cb0001800005e4c00002ef6800016f340000b356000300000a858000053ed000028e6800013eac0000c342b20985600004b85000024b200009000140002000008a82180805200003fed000120003c000073d20002800006bd40003c0000625400002fe800001df06e81980585200002bcd000120003c00004bd200028000043d40003c00003a5400001be8000013f04680f803052000017cd00001ee05300ab680009000008f5000003f2800001b52000013a02c100000130a00000765000047b0ee02350080800000347

theorem cut7 (cfg : Conditions G) : Excluded G roots 8 :=
  advance (lo := 7) cfg (cut6 cfg) part7 (by decide +kernel)

def part8 := unpack 0x1672165d164816351622160f15e015bf15ac158b156a155715441515150214e114b2146714461433142013ff13ec13cb13aa136d134c132b1318130512e412b5129412731260124d121e120b11ea11bb119a1179112e110d10fa10d910c610a510841055103410130ff20fdf0fcc0f9d0f7c0f690f480f270ef80ed70eb60e950e820e610e400e1f0e0c0deb0dca0d9b0d880d670d460d250d040cd50cb40ca10c800c5f0c3e0c1d0bfc0bcd0b820b610b4e0b3b0b280af90ad80ac50aa40a830a700a5d0a2e0a1b09fa09cb0980095f094c09390918090508e408c30886086508440831081e07fd07ce07ad078c0779076607370724070306d406b3069206470626061305f205df05be059d056e054d052c050b04f804e504b60495048204610440041103f003cf03ae039b037a035903380325030402e302b402a10280025f023e021d01ee01cd01ba0199017801570136011500e6009b007a00210000
  0x2fc001be000ff000120003c000780005511520f0000a8f48000a0000a645000052fa400078000f0000a3e28b5e00028000283d4000143e4faa40002afca7829149e1480004ef2000068000f00009af68000e0000980700004bfb400026fc9922581a00012bc9000094d40000a0001e000123ea000092f2411400011fc900008ed48000f0001e000119c45ebc0005000044fa800022bc8854000043f2400021b52000139a49c91aa428a0000213080003800020bdc00038000203dc0000ffc5000081e1f8940000fbab00007cc580003dd9000040000900007991e0500000efed0001c0000ebee000074e680003b70e64d000072d2000038e280001c2d4000200001ba500000dac500006cf68000e00006af7000034f340001af868768000b000066c5800032fb40001939a0000c7a5000067d18a880000c38a0001c0000bfee00005ee280002eeac000173160000b76a000060b1691400010763d50dea2c8100001628e0002400078000f00005521501e0000a7e9000140000a2aa000050f48000f0001e00009dc26ebc0005000025fa8000133c4a4480002b78a5027a09229000048e40000d0001e00008bed0001c0000860e000042f680002378884208340001039200007fa8000140003c0000f3d400007be1daa80000eb92000073a90001e0003c0000df836d78000a000034f500001af86688000032e4800018ea400011f43e90e103014000017e140007000016fb80007000015fb80000ab88000059c149280000a35600004f8b000026b280008000120000492118a000008bda00038000083dc00003fcd000021e0789a00003ba500001cc500000dda8000580000ce2c0000628a00002fed0001c00002bee000014e680000b70262d0001000002328000010f6800007f3400003b4a000025a06b10000033140003800002bdc000013c4000008d5800003e2c00001ad4000017602aa80000bac25a06900402800001d1c0002ba8ad92b205750090e00000326

theorem cut8 (cfg : Conditions G) : Excluded G roots 9 :=
  advance (lo := 8) cfg (cut7 cfg) part8 (by decide +kernel)

def part9 := unpack 0xffc0fe90fc80fb50f940f810f600f150ef40ee10ece0e9f0e7e0e6b0e4a0e290dfa0dd90dc60da50d840d630d420d2f0d0e0ced0ccc0cb90c980c770c480c350c140bf30bd20bb10b820b370b160b030ae20acf0aae0a8d0a5e0a3d0a1c09fb09e809d509a60985097209510930090108e008bf089e088b086a08490828081507f407d307a407910770074f072e070d06de06bd06aa0689066806470626060505d6058b056a05570544051504f404e104c0049f048c046b044a040d03ec03d903b803970376035503420321030002df02be02810260024d022c020b01ea01c901a80187017401530132011100f000cf00ae0071005000210000
  0x9000140000f7e9000140000f3ea000140000efea00007cf1ea87851d8920000ebc800012000280001ce87224800038fb40007000037fb80001bb9a0000e1c368340001b3500002c0001ab160000d3ed000068e6800033ea00004800032d24000191ca0000c7ed0001c0000c3ee000060e680003170be6d000160000bb8b00005cf680002df3400016b4a0000bda2ca200001d346b51990581400002be10000700002afb80007000029fb800014b8a0000a9c288a00001435600009f8b00004eb2000090001400009942592400012bda00038000123dc00008fcd000049e1185a00008ba4000044c4000021da00004800020d24000101ca00007fed0001c00007bee00003ce680001f7076cd000160000738b000038f680001bf340000db4a000075a1ac100000d310000380000cbdc000063c5000030d5800017e2c0000bad0000067616a2000015ac4d810942c02000015d1c00050000b000029b0a0d400004fe90001c00004bee000024e48000e000022f7000010f2400009b82350809200003fa80001c00003bee00001ce400000dea400006b1200038000063dc00002fc8000016d480000ae2400007b0195050500000276400010000023ed000010e6800007e9000003b1200001b6900000ca40000800000af6800004f340000234800000f89000006b4800002d2000004a80b5010080000072700002a90094e00000306

theorem cut9 (cfg : Conditions G) : Excluded G roots 10 :=
  advance (lo := 9) cfg (cut8 cfg) part9 (by decide +kernel)

def part10 := unpack 0x10c210af109c1089105a1039102610050ff20fd10fa20f8f0f7c0f4d0f3a0f270ef80ec90eb60e950e820e610e320dcb0daa0d970d840d630d500d3d0d0e0ced0cb00c8f0c7c0c690c480c270c140bf30bd20b950b740b610b4e0b2d0b0c0af90ad80ab70a7a0a670a540a410a0409e309c209930980096d094c0939091808f708e408d108a2088f086e083f07f407e107ce07ad077e075d074a0729070806f506d406b3068406470634062105f205df05cc059d056e054d053a0527050604d704b604a30490046f0440041f03e203cf03bc039b0388036703460333032002f102de02bd028e02430230021d01fc01cd01ac01990178015701440123010200d3009600210000
  0x340006800050000a000101e3ff140001f9da000140001f1ca000140001e9ca0000f783cbb400040000900007791d85000020000480003a48e6a800007571c99a000140001c18a000140001b98a0000df836b3400020b08171f587831c486c16800035fb000070000d000068f7000050000a0000cc6328b4000193dc0000d3e33a8c60e000062e60000d0000a0000be2e00005ef68000a00005cb500002dfb4000183c5d31685a0000b3cc0001a0002000015a500000abed0000a0000a66e000052f680002bf8a86288b40004000080001000009f627509b2800004cf2800025f1400014384a760000e0001e00008fee0001a00008ae5000044f70000d0001a000085c20b94000680001ffb4000103c3e57000024788ca21a07a6e0000a000380000ebdc000077e1cb940000e39a000340000d85a00006be50000a000067ed000032e680001a7062e500003ce0df43076000080001200005d2168a000040000900002b90a950000058e14b300000a3da000380007800012fb800009bc2457000011f3400070000f000020f7000010f83eae00001ee6800013f04460e8b400070000f00001af70000d0000186280000bfb800068000d000015e0518a0003400004bda000027e08ab800006fc19505901017000050001c00001bee00000ef0318a000017cd0001a0000126d000008f280005000006f6800002f3400001f80462800007f015a01b300001ab861d161c4960bcc1c200858000003a4

theorem cut10 (cfg : Conditions G) : Excluded G roots 11 :=
  advance (lo := 10) cfg (cut9 cfg) part10 (by decide +kernel)

def part11 := unpack 0xb580b450b320b1f0afe0ab30a920a7f0a6c0a4b0a380a1709da09b909a609930972095f093e090108e008cd08ba08a70894085708360823081007fd07c0079f0762074f072e070d06ec06bd06720651063e062b0618060505e405990578056505440523051004ef04ce04910470044f043c0429040803f503d40397038403630342032102f202d102b0029d028a027702640227020601f301e001cd0190016f0132011f00fe00dd00bc008d006c004b0000
  0x50000a00014000280002ab10000162c57a15905402800029fa400070000f000050f70000f00004ef7000028f89e62683800013392000140005000024fa80005800023fac00012bc48b11a8a00008bc90001c0003000078000d000042f1074406600001ffb800068000f0001800007be1e6076cd00003af7000021f87da1ce38000500001bda80000dbca00006bc5000038e0d1120000a5c25c0888198a40000cb50000140002800050000a00005ac4000030b0be82e40b00a000057ec0001c000053ee000028e60000e000026f7000012f300000ab827309018000047a9000022c4000050001400003fea0001600003beb000020f07ac1ca28000a00001ab500000cf940000638a000037c0b8a000005b5200002b890001c0003000078000d000012f04741066000007fb800068000f0001800001be066016cd00000af7000009f81da04e380005000003da800001bca00000bc5000008e01110000007a9000002c4800018e04320a200228

theorem cut11 (cfg : Conditions G) : Excluded G roots 12 :=
  advance (lo := 11) cfg (cut10 cfg) part11 (by decide +kernel)

def part12 := unpack 0xb580b450b320b1f0afe0ab30a920a7f0a6c0a4b0a380a1709da09b909a609930972095f093e090108e008cd08ba08a70894085708360823081007fd07c0079f0762074f072e070d06ec06bd06720651063e062b0618060505e405990578056505440523051004ef04ce04910470044f043c0429040803f503d40397038403630342032102f202d102b0029d028a027702640227020601f301e001cd0190016f0132011f00fe00dd00bc008d006c004b0000
  0x50000a00014000280002ab90000162457815905402800029fac00070000f000050f70000f00004ef7000028f89e22683800013396000140004000024fa00004800023fa400012bc48911a0a00008bcb0001c0003000078000d000042f1074407600001ffb800068000f0001800007be1e6076ed00003af7000021f87da1ce38000400001bca00000dbca00006bc5000038e0d1160000a5c25d0888199ac0000cb54000140002800050000a00005ae400003090be02e40b00a000057ec0001c000053ee000028e60000e000026f7000012f300000ab827109018000047ab000022c5000050001000003fe80001200003be9000020f07a41c828000800001a9400000cf940000638a000037c0b9a800005b5600002b8b0001c0003000078000d000012f04741076000007fb800068000f0001800001be066016ed00000af7000009f81da04e380004000003ca000001bca00000bc5000008e01114000007ab000002c5800018e04360a20026a

theorem cut12 (cfg : Conditions G) : Excluded G roots 13 :=
  advance (lo := 12) cfg (cut11 cfg) part12 (by decide +kernel)

def part13 := unpack 0x79b078807750762071706f606e306d006a10680065f064c0639061805e905c805b5059405730560054d052c04fd04dc04830462044f043c041b040803e703aa0389037603550334031302e402c302b0029d027c02690248020b01ea01d701b60195017401450132011f00fe00cf00ae008d006c003d0000
  0x68000d0001a000340000ef03a30e48381680001bfb000070000e00003540d01c000067ed000032e60000d0001c00005fee000030f0b85a00005bcc00018000057ed00002ae68000d0001c00004fee000028f098da00004bcc000036e0c742c30a482416000011e94000400009000020f40000900001ef4800010f83f20e8a0000073980001000006bda000033cd000018d600000de82e2c000016c28000800008000027e800012000023e9000014f04a41044000007f300002000006fb40000339a000017ac00000ed028d8000200007800003fa0000023c0694000002f300000135800000784000009c009ca00004580ab802c5

theorem cut13 (cfg : Conditions G) : Excluded G roots 14 :=
  advance (lo := 13) cfg (cut12 cfg) part13 (by decide +kernel)

def part14 := unpack 0x6b406a10680066d065a063905ee05db05c805a70578056505520531050204c504a404910470044f042e040d03ec03d903b8039703760355033402f702e402d102b002810260024d022c020b01ea01bb019a0187017401530124010300f000cf00ae008d005e003d0000
  0xd0001c000067ed0001a0003c0000c35e000069e19706281783400050000f00002cf5000016f8576a000100003c0000a3d0000053e13ca00000bbc2a70998a00004bcc000140000476a00002272800010fb40000839a00003fac0001000003b2800001c6280000dfb400006b9a000033ac000024d078c18160000b0001e00002beb000016f05296000027ca00016000023ed000010e6800007ea800004b40eb5000006e1400048000f00000af4800005f81309000008e400009000006f6800002f340000135000000fa01ca000000b0a00002f8063802c4

theorem cut14 (cfg : Conditions G) : Excluded G roots 15 :=
  advance (lo := 14) cfg (cut13 cfg) part14 (by decide +kernel)

def part15 := unpack 0x15f215df15cc15b915a6155b15481535152214f314d214bf14ac147d145c141f140c13f913d813a9139613831362133312e812c712b412a112721251123e121d11fc11cd11ac1199117811571136111510d810b710a41091107e106b1020100d0ffa0fe70fb80f970f840f710f420f210ee40ed10ebe0e9d0e6e0e5b0e480e270df80dad0d8c0d790d660d370d160d030ce20cc10c920c710c5e0c3d0c1c0bfb0bda0b9d0b7c0b690b560b430b300ae50ad20abf0aac0a7d0a5c0a490a360a0709e609a909960983096209330920090d08ec08bd08720851083e081d07fc07db07ba07a70794076507440731071006ef06c0069f06620641062e061b060805f505aa05970584057105420521050e04fb04cc04ab046e045b0448042703f803e503d203b1038203370316030302e202c102a0027f026c0259022a020901f601d501b4018501640127010600f100dc00c700b200210000
  0x57c00040000800010000240002a68a8929d4a61400005000120002800028e8a294000050f9400048000a00009fa27a5000013be50000a4f28389cd28000500014000133ea00009af261ca00028000780004afa800025bc9455000052f936c4b99264b000092e60000d0001a0001208479b400023bca00014000233da000117cd00008de22a8a000113ac0001e00010eaf000086f6000042f2800021354000123a4419062c000082c2000080001000020000480004058ff23f28fa280000a00024000580003d58f328000078f280009000160000ed63aca00001d3ca0000f7e3bf0e7a50000a0002c0001c3d60000e3e37b9400058000f00006cf5800036f8d6ab00007cf1c986e31a8940000d3cc0001a0003400019d06636800032f940002800031fb400018b9a0000c9c30d94000183580003c0001795e0000bbec00005ce580002deac0001a345f3168580000b384000100002000040000f000057b15a8555150900001400050000b000051b1429000009fe5000140002c000136c4ca4000025f9400014bc4ee12b4a000200007800023fa0000123c46540000500010000087e8000044f1098a0000a7e24b88a4208a4000103980003c0000f95e00007bec00003ce400001dea000068000d00003940e05a00006fe50000a00006bed000034e680001b706705000032d600001fe8746188b00000c308000240004800090001e00005d616d058a1592400028000a00016000051613d2400009bca000280005800012584749000022f2800014f84bc10e9400048000f00001ef480000ff83aa90000a0002400006bd2000037e0cb140000abc2070708181400000bf30000780000aabc000053d8000027c9000012d48000d0001a0000208078b400003bca00014000033da000017cd00000de02a4a000013ac000016d044c0816000003e10002fe0019f000ef8006fc0002ab081b16282f901a005701180350080800000367

theorem cut15 (cfg : Conditions G) : Excluded G roots 16 :=
  advance (lo := 15) cfg (cut14 cfg) part15 (by decide +kernel)

def part16 := unpack 0x11881175115411411120110d10fa10d910aa105f103e102b100a0fe90fd60fb50f940f650f440f310f1e0f0b0eea0ead0e8c0e790e580e370e240e030de20da50d840d710d5e0d4b0d0e0ced0cda0cc70ca60c930c720c5f0c3e0c1d0bd20bb10b9e0b8b0b6a0b570b360b230b020ae10a960a750a380a250a0409e309c20993094809270914090108e008b10890087d085c083b081a07eb07ca07a9079607830762074f072e071b070806e706b8066d064c0639061805f705d605b505a205810560053f051e04e104c0049f048c047904660429040803f503e203c103ae038d037a0359033802ed02cc02b902a6028502720251023e021d01fc01b1019001530140011f00fe00dd00ae008d006c00210000
  0x80001e00010fe80001400010bea000140003c00020bd4000107e40c28000223c86a2124801400003ff14000500003ec280001f3d0000380001ebdc0000f3c800007be1e2900000efa500010000280005000039c280001d687491c8500000e3ed0001c0000dfee00006ee68000e00006cf7000035f340001c386d31a85a0000d3a500010000280004800033d0cd2328a0000193da000200007800030fa0000500002ffa8000780002ec28000173d20000c5e3050bd22d8a000016b9a00020000780002bfa0000500002afa80007800029c2800014bd20000b1e2b50a92288a00001439a0000c7c2ce09f6d0001000009bea00004ce5000025ea000013b44a9280003f68ed234209205000048c20000a0001e00008bea000046f11214000087c800008000083ed000040e680001fea000010b43ea400001ee140000f2ca00020000480001cfa0000500001bfa8000500009000034f500001af8670a00003af0e283690c850000063cb0001800005e6c00002ef6800016f340000b356000300000a858000053ed000028e6800013eac0000c342b30985600004b85000024b200008000140002400008a82190805000003fed000100003c000073d00002800006bd40003c0000621400002fe900001df06e81990585000002bcd000100003c00004bd000028000043d40003c00003a1400001be9000013f04680f903050000017cd00001ee05300ab680008000008f5000003f2800001b50000013a02c900000130a00000765000047b0ee42350080800000347

theorem cut16 (cfg : Conditions G) : Excluded G roots 17 :=
  advance (lo := 16) cfg (cut15 cfg) part16 (by decide +kernel)

def part17 := unpack 0x11881175115411411120110d10fa10d910aa105f103e102b100a0fe90fd60fb50f940f650f440f310f1e0f0b0eea0ead0e8c0e790e580e370e240e030de20da50d840d710d5e0d4b0d0e0ced0cda0cc70ca60c930c720c5f0c3e0c1d0bd20bb10b9e0b8b0b6a0b570b360b230b020ae10a960a750a380a250a0409e309c20993094809270914090108e008b10890087d085c083b081a07eb07ca07a9079607830762074f072e071b070806e706b8066d064c0639061805f705d605b505a205810560053f051e04e104c0049f048c047904660429040803f503e203c103ae038d037a0359033802ed02cc02b902a6028502720251023e021d01fc01b1019001530140011f00fe00dd00ae008d006c00210000
  0x90001e00010fe90001400010bea000140003c00020bd4000107e40ca8000223c86a2120801480003ff14000500003eca80001f3d2000380001ebdc0000f3c900007be1e2920000efa500012000280005000039ca80001d687481c8520000e3ed0001c0000dfee00006ee68000e00006cf7000035f340001c386d31a85a0000d3a500012000280004000033d0cd0328a4000193da000240007800030fa4000500002ffa8000780002eca8000173d00000c5e3050bd02d8a400016b9a00024000780002bfa4000500002afa80007800029ca800014bd00000b1e2b50a90288a40001439a0000c7c2ce09f6d0001200009bea00004ce5000025ea400013b44a8280003f68ed034209205000048c20000a0001e00008bea000046f11254000087c900008000083ed000040e680001fea400010b43ea480001ee140000f2ca00024000400001cfa4000500001bfa8000500008000034f500001af8672a00003af0e283680c852000063cb0001800005e6c00002ef6800016f340000b356000300000a858000053ed000028e6800013eac0000c342b30985600004b85000024b200009000140002000008a82180805200003fed000120003c000073d20002800006bd40003c0000625400002fe800001df06e81980585200002bcd000120003c00004bd200028000043d40003c00003a5400001be8000013f04680f803052000017cd00001ee05300ab680009000008f5000003f2800001b52000013a02c100000130a00000765000047b0ee02350080800000347

theorem cut17 (cfg : Conditions G) : Excluded G roots 18 :=
  advance (lo := 17) cfg (cut16 cfg) part17 (by decide +kernel)

def part18 := unpack 0x1672165d164816351622160f15e015bf15ac158b156a155715441515150214e114b2146714461433142013ff13ec13cb13aa136d134c132b1318130512e412b5129412731260124d121e120b11ea11bb119a1179112e110d10fa10d910c610a510841055103410130ff20fdf0fcc0f9d0f7c0f690f480f270ef80ed70eb60e950e820e610e400e1f0e0c0deb0dca0d9b0d880d670d460d250d040cd50cb40ca10c800c5f0c3e0c1d0bfc0bcd0b820b610b4e0b3b0b280af90ad80ac50aa40a830a700a5d0a2e0a1b09fa09cb0980095f094c09390918090508e408c30886086508440831081e07fd07ce07ad078c0779076607370724070306d406b3069206470626061305f205df05be059d056e054d052c050b04f804e504b60495048204610440041103f003cf03ae039b037a035903380325030402e302b402a10280025f023e021d01ee01cd01ba0199017801570136011500e6009b007a00210000
  0x7fc0043e0023f000120003c000780005519520f0000a8f48000a0000a645000052fa400078000f0000a3e28b5e00028000283d4000143e4faa40002afca7829149e1480004ef2000068000f00009af68000e0000980700004bfb400026fc9932581a00012bc9000094d40000a0001e000123ea000092f2411400011fc900008ed48000f0001e000119c45ebc0005000044fa800022bc8854000043f2400021b52000139a49c91aa428a0000213080003800020bdc00038000203dc0000ffc5000081e1f8d40000fbab00007cc580003dd9000040000900007991e0500000efed0001c0000ebee000074e680003b70e66d000072d2000038e280001c2d4000200001ba500000dac500006cf68000e00006af7000034f340001af868768000b000066c5800032fb40001939a0000c7a5000067d18a880000c38a0001c0000bfee00005ee280002eeac000173160000b76a000060b1691400010763d50dea2c8100001628e0002400078000f00005531501e0000a7e9000140000a2aa000050f48000f0001e00009dc26ebc0005000025fa8000133c4a4480002b78a5027a09229000048e40000d0001e00008bed0001c0000860e000042f680002378886208340001039200007fa8000140003c0000f3d400007be1daa80000eb92000073a90001e0003c0000df836d78000a000034f500001af86688000032e4800018ea400011f43e90e103014000017e140007000016fb80007000015fb80000ab88000059c149a80000a35600004f8b000026b280008000120000492118a000008bda00038000083dc00003fcd000021e078da00003ba500001cc500000dda8000580000ce2c0000628a00002fed0001c00002bee000014e680000b70262d0001000002328000010f6800007f3400003b4a000025a06b10000033140003800002bdc000013c4000008d5800003e2c00001ad4000017602aa80000bac25a06900402800001d1c0002ba8ad92b205750090e00000326

theorem cut18 (cfg : Conditions G) : Excluded G roots 19 :=
  advance (lo := 18) cfg (cut17 cfg) part18 (by decide +kernel)

def part19 := unpack 0xffc0fe90fc80fb50f940f810f600f150ef40ee10ece0e9f0e7e0e6b0e4a0e290dfa0dd90dc60da50d840d630d420d2f0d0e0ced0ccc0cb90c980c770c480c350c140bf30bd20bb10b820b370b160b030ae20acf0aae0a8d0a5e0a3d0a1c09fb09e809d509a60985097209510930090108e008bf089e088b086a08490828081507f407d307a407910770074f072e070d06de06bd06aa0689066806470626060505d6058b056a05570544051504f404e104c0049f048c046b044a040d03ec03d903b803970376035503420321030002df02be02810260024d022c020b01ea01c901a80187017401530132011100f000cf00ae0071005000210000
  0x9000140000f7e9000140000f3ea000140000efea00007cf1ea87851d8d20000ebc800012000280001ce87234800038fb40007000037fb80001bb9a0000e1c368340001b3500002c0001ab160000d3ed000068e6800033ea00004800032d24000191ca0000c7ed0001c0000c3ee000060e680003170be4d000160000bb8b00005cf680002df3400016b4a0000bda2ca200001d346b51990581400002be10000700002afb80007000029fb800014b8a0000a9c288a00001435600009f8b00004eb200009000140000994259a400012bda00038000123dc00008fcd000049e1185a00008ba4000044c4000021da00004800020d24000101ca00007fed0001c00007bee00003ce680001f7076cd000160000738b000038f680001bf340000db4a000075a1ac100000d310000380000cbdc000063c5000030d5800017e2c0000bad0000067616a2000015ac4d810942c02000015d1c00050000b000029b0a09400004fe90001c00004bee000024e48000e000022f7000010f2400009b8235080d200003fa80001c00003bee00001ce400000dea400006b1200038000063dc00002fc8000016d480000ae2400007b0195050500000276400010000023ed000010e6800007e9000003b1200001b6900000ca40000800000af6800004f340000234800000f89000006b4800002d2000004a80b5010080000072700002a90094e00000306

theorem cut19 (cfg : Conditions G) : Excluded G roots 20 :=
  advance (lo := 19) cfg (cut18 cfg) part19 (by decide +kernel)

def part20 := unpack 0x105f104c1039100a0ff70fd60fc30fa20f8f0f6e0f230f020eef0edc0ead0e9a0e790e660e450e320e110dc60da50d920d710d5e0d3d0d2a0d090cf60cd50c8a0c770c560c430c220bf30be00bbf0bac0b8b0b5c0b1f0b0c0af90aca0aa90a960a830a540a330a200a0d09ec09cb09b80997098409630950093d092a08ed08da08b908a60885084807ef07dc07c9079a0787076607370724071106e206cf06ae067f066c065906380617060405e305d005af059c0589057605390526050504f204d10494043b04280415040203d303b2039f038c035d033c0329031602e702d402b302a0027f0242022f021c020901cc01b9019801850164012700ce00210000
  0x58000c000180000fc43e83c000600003de34000680003c83c000680003b93c0001f3c7ad1e20763700003afac00060000c00007321c81e000300001c31c000380001b81e000380001b09e0000e3e37f0db0359b40001abd6000340001a35c0003800019b9a0003c0001909e0003c0001881e0000cfc32e8c70309b0000680002feb8000700002efb400017bc5cd60000e00005ae68000e000058f680002cf8afcc000060f16f856d58000f000120000a842983c00014bd60003c0005000028109e0f00004ef58000c0001e0000964f00004af60000f000048f60000f000046f60000f0001200024000113043a109520003c000103d40003c0000fbd2000083e1fd07b2c00004cf126c47a11643c16000060001e00007441c83c000300001bf980000e3c3685800070001e00006841983c0003800018f9c0000cbc30858000c0001e00005a0f00002cf60000f00002af60000f000028f60000f0000c0001800009b02570914c0003c00008bce0003c000083cc000047e10b83ecc00002ef0aec29709d81e160000c0001e0003c00006fc1ad700000cfb000078000f000017f05b9a00002bec0001e0003c00004d412078000f000010f58000f00000ef5800008f81fc06eb00007800060000c0000176053812a60001e00000fe70001e00000be6000008f019c046580000e7831c0a68190019b00001ffc74e1a7455c14684d90ee03570bd81d300856000003c5

theorem cut20 (cfg : Conditions G) : Excluded G roots 21 :=
  advance (lo := 20) cfg (cut19 cfg) part20 (by decide +kernel)

def part21 := unpack 0x158715741561154e153b15281515150214c514b21491142a140913f613e313c213931372135f133e131d130a12f712d612c312a2126512521231121011e1119611751162114f113c11291116110310f010b310a0107f10180ff70fe40fc30fa20f8f0f7c0f5b0f2c0f0b0ef80ee50ec40eb10e900e530e400e1f0dfe0dcf0d840d630d500d3d0d1c0d090ce80cd50cc20caf0c800c6d0c4c0be50bc40bb10b9e0b7d0b4e0b2d0b1a0af90ad80ac50ab20a910a7e0a5d0a200a0d09ec09cb099c09510930091d090a08e908d608b508a2088f087c084d083a081907b20791077e075d073c0729071606f506c606a50692067f065e064b062a05ed05da05b905980569051e04fd04ea04d704b604a304820461044e042d041a03f903d803a9035e033d032a030902e802c702b402930280025f023e020f01ee01cd01ba0199018601650144011500f400d3008800210000
  0x14f800060000c0001c000300009000120002800028b4a1a280920001c0002790e00014d852d949451b93e84e818000273da00024000700004cfb800026bc984480004bf34000700004afb80002539a000240007000048fb80007800047fa400024bc90d2391200038000233dc000117c900008de22a5a000137c4b51272448b40002234a000180003000070000c00028000500009000082d206480250000700007e43800043610b6424906e3fa0fa0600007cf68000e00007af700003cf3400050000e000076f700003bf8ea8a000074e68000a0001c0000e3ee0001e0000dfea000072f1c346e450000e00006cf7000035f240001b786aa680003df0f1439c8d22d000068d280006000180000cba6000160000c7a60000c00024000500003050be490000e0000bba6000066d193062b185c5e41700c0000b7ed0000c00038000163dc0000b3e2ba1800015b9a00038000153dc0000a7cd0000c00038000143dc0003c00013bcc0000a3e27e89a860001c000097ee00004ae30000267092cd00005ae155c5261205a00008fa50000e000300001134e0002c00010b4e0001c00048000a00003fa0f892000180000f34e00008ba21e083620307a81d81c0000ebda000380000e3dc00006fcd0000e000380000d3dc00006be19a1c0000cb9a0001c0007000017fb80007800016f9c0000c3c2ed0b10e000380000abdc000053c600002be0a1da000073c1b3862c138b400009b4a000300007800011fb0000780001083c000083d80003c0000789e00018000071cc000037e500001df06a18000049e11583f00c9b0000063960003000005bda00002bcd000014d58000f000012078000600001073000007f94000047c0e35800006f30000033580003c0000289e00018000021cc00000fe5000009f01a1600000bcc000004d600000be827805c0066b0000a7d21e8679119c2560090a00000384

theorem cut21 (cfg : Conditions G) : Excluded G roots 22 :=
  advance (lo := 21) cfg (cut20 cfg) part21 (by decide +kernel)

def part22 := unpack 0x1314130112ee12db1290126f125c1249121a11f911d811c511a411831170115d113c110d10ec10d910c610a5107610550ffc0fdb0fc80fb50f940f810f600f230f020eef0ece0ead0e8c0e5d0e3c0e290e160df50de20dc10d840d630d500d2f0d0e0ced0cbe0cab0c980c770c480c270c060be50bb60b790b660b450b240b030af00acf0aae0a7f0a6c0a4b0a2a0a0909e809b909980985096409430922090108e008b1089e087d085c083b0828080707e607b707a4078307620741072006f106d006bd069c067b065a0639061805e905d605b5059405730560053f051e04ef04dc04bb049a047904580429040803f503d403b30392037103500321030e02ed02cc02ab0298027702560227021401f301d201b1019001610140012d010c00eb00ca00a9008800590000
  0xd0001a00034000680004a612684911220d000090f60000e0001c00011ca468b8000233da000117cc00018000113ed000088e68000d0001c00010bee000086f2101a000107cc0001a00038000203dc000103e3f9340001fb9800011fc45690e84110fa0c00007cd5800060000e0000f3e60000e0000efe700007af1e1c760300003af300002800039fb40001cb9a0000e3ac000074d1c0180000df8b0000c000140001b3cc0001c0001abce0000dbe35b8d2a6000068e600005000066f6800032f34000193580000cfa3193000030000f000060f3000030f8bee600005ee600002eeb00001730a0000c582dc2c0001ef06e8168d600018000161cc0000ae6a000056f68000e000054f7000029f34000157852868000b000050c5800027fb400013b9a00009baa000051d1324a000097890001c000093ee000048e5000023eac00011b1600008b6900004ab1115200018000109cc00008269000040f68000e00003ef700001ef340000ff83c868000b00003ac580001cfb40000e39a00006fa900003bd0da8a00006b8a0001c000067ee000032e4800018eac0000c31600005f6a000034b0b954000240000b2920000570700002af68000e000028f7000013f340000a7826368000b000024c5800011fb400008b9a000043a7000025d0818a00003f860001c00003bee00001ce380000deac00006b160000336600001eb0614c0002400005a9200002b06000014f68000e000012f7000008f3400004f810368000b00000ec5800006fb40000339a000017a600000fd029ca000013870001c00000fee000006e3000002eac0000131600000767000008b0094e0000b3621d05b20bb802c4

theorem cut22 (cfg : Conditions G) : Excluded G roots 23 :=
  advance (lo := 22) cfg (cut21 cfg) part22 (by decide +kernel)

def part23 := unpack 0xb160b030af00add0aca0ab70aa40a670a540a3309cc09ab0998098509640951093008f308d208bf08ac088b0878085708360823080207b7079607830770074f073c071b06fa06e706c6067b065a06470626060505f205d105b005810528050704f404e104c004910470045d043c041b03fa03cb03aa0397037603630342031302f202d102b0029d028a025b0248022701f801d701c401a3018201610132011f00fe00dd00bc009b006c00210000
  0x180003000070000c0002400048000a000052b146850248000700004e5380002b78abc2a50a6e27a89a0600004cf2800060000e000093e60000e00008fe700004af121c4603000022f1400030000f000042f30000f0000401780001ff98000780001ef9c00010fc41e0f9c3c0300001df1400038000f000038f38000f0000361780001af9c0007800019f980000e7c37e0d183203800018f140005000017c940000bbd2000380000b3dc000057c900002de0a952000097c224874e18305285000028d58000c0001e00004bec000026f09098000047c90001e000043e5000020e600000feb000008b41e5480000ee2c000780000dabc000780000cfa800006bc182480000bf3000005b5800002b8b0001e0003c00004ec125480009000010f4800008f81e6a00000ee60000a00000cf6800005f3400002b5800001ba04c300007800003fa800001b9800000bac000004c480000460072b000027c07281490085600000364

theorem cut23 (cfg : Conditions G) : Excluded G roots 24 :=
  advance (lo := 23) cfg (cut22 cfg) part23 (by decide +kernel)

def part24 := unpack 0xb160b030af00add0aca0ab70aa40a670a540a3309cc09ab0998098509640951093008f308d208bf08ac088b0878085708360823080207b7079607830770074f073c071b06fa06e706c6067b065a06470626060505f205d105b005810528050704f404d304c0049f0470044f042e040d03fa03e703c603970376036303420321030002d102b0029d028a025b0248022701f801d701c401a3018201610132011f00fe00dd00bc009b006c00210000
  0x180003000070000c00028000500009000052b146450250000700004e5380002b78abc2a48a6e27a89a0600004cf2800060000e000093e60000e00008fe700004af121c4603000022f1400030000f000042f30000f0000401780001ff98000780001ef9c00010fc41e0f9c3c0300001df1400038000f000038f38000f0000361780001af9c0007800019f980000e7c37e0d183203800018f140004800017d140000bbd4000380000b3dc000057ca00002de0a954000097c225074e18305285000028d58000f000026578000f000024f4800012f8464a000022e6000010eb00000831600030000780000efb000007bc1c2600000df28000780000cf940000639800002fac00001ad0595400002b8b0001e0003c00004ec12550000a000010f5000008f81e6900000ee60000900000cf6800005f3400002b5800001ba04c300007800003fa800001b9800000bac000004c480000460074b000027c07e81490085600000364

theorem cut24 (cfg : Conditions G) : Excluded G roots 25 :=
  advance (lo := 24) cfg (cut23 cfg) part24 (by decide +kernel)

def part25 := unpack 0x1719170416ef16dc16c916b616951682166f165c162d161a15f915921571155e154b152a151714f614d514c214a1145614351422140f13ee13db13ba139913861365131a12f912e612d312b2129f127e12411220120d11ec11cb11b811971176114710ee10cd10ba10a7108610571036102310020fe10fc00f910f700f5d0f3c0f290f080ed90eb80e970e760e630e500e210e0e0ded0dbe0d9d0d8a0d690d480d270cf80ce50cc40ca30c820c610c320be70bc60bb30ba00b8d0b6c0b590b460b330b040af10ad00a690a480a350a220a0109ee09cd09ac09990978092d090c08f908e608c508b208910870085d083c07f107d007bd07aa078907760755071806f706e406c306a2068f066e064d061e05c505a405910570055d053c050d04ec04cb04aa04970484046304340413040003df03be039d036e034d033a032702f802e502c40295027402610240021f01fe01cf01bc019b017a01590138010900be009d008800210000
  0x57e002ff0018f800060000c000300002bb580001800048000a0000aba2a8920001c0002a2cc000161e57f15b6563952a5381800029bca000180007800051f9800078000508bc000283cc0003c00027bce000149e51593ee4e8180002738a00018000780004cf98000780004b8bc00025bcc0003c000253ce000135e4c592ae4981800024b8a000240005000047fa40005000046fa8000243c8ea23092000117c50000e000112c5000088f30000e000086f7000042f1800021f88453000052f137448c914c41a1400020b5600030000780003ffb0000203c7e0600003ef18000780003df940001eb980000f3ac00007cd1e14c0000ef8b0001e0000eaaf0001e0000e7e7000074f1c80c0000e3cc000070d6000037e2c00078000f00006db1b14c000180001abcc0000d7e34c1c0001a3980001c00019bda0000cbcd000064d6000033e8c66c0001e0000c3e7000060e600002feb000017b0c0000c582eb2c00020707671b985c1580002dd90000380007000180000afac0000e00024000500002a50a6490000c0000a367000059f163856b15585251400e00009fe50000e0003c000133ce0003c0001285e000093e70001e00008fe600004df12ec4861180e00008bc50000e0003c00010bce0003c0001005e00007fe70001e00007be6000043f106c3e60f00e000077c500012000280000e3d2000280000dbd4000073e1bd06a49000034e28000600003272800018f9c0007000017fb80000bb8e000061c16a9c00013b844a0ea43370b10a000057ab0001e000052af0001e00004fe6000028f0980e00004bcc000024d6000011e2c00060000f000020f6000010f83e0c00001ee38000f00001cf280000df3000006b5800003ba0ca9c000063160003c000780000b582aa70000e000027e7000014f04a0c000023cc0000c00001fed00000ee6800006eb000004340c360000f00000af3800004f300000235800000f8600000bc019d6000055811382ec028ac000012c8002df0000b3b2ca8b19169c0360094800000348

theorem cut25 (cfg : Conditions G) : Excluded G roots 26 :=
  advance (lo := 25) cfg (cut24 cfg) part25 (by decide +kernel)

def part26 := unpack 0xfdb0fc80fb50f940f570f360f230f020ee10ece0ead0e8c0e790e580e370e240e030de20db30d680d470d340d210d000ced0ccc0c8f0c6e0c5b0c3a0c190bf80be50bc40ba30b820b450b240b110af00acf0abc0a9b0a7a0a4b0a2a0a170a0409d509b4099309720951092208e508c408b1089e087d086a0849080c07eb07d807b70796077507620741072006ff06c206a1068e066d064c062b060a05e905ba05990586057305600523050204ef04dc04bb04a8048704740453043203e703c603b303a0037f036c034b0338031702f602ab028a024d023a021901f801d701a80187016601530132011100f000cf00ae008d005e00210000
  0x4800090000e0000f2c900007b71e98782480003bf98000700003afb80001d38c000180001cbd20000e3c90000e0000df2600006ef48000e00006cf7000035f240001b786a6480003b70e723838d206000068d280009000180000cbec000180000c7ec000066f191c6224800030f18000300002ffb000017b980000bba90000c0000b7ec00005ae600002cea400018345c71600c0000af850000c0000aae5000054f58000e000052f7000028f2c00014f850a5800027ea800078000f00004de1335e000097eb00004ae6000024eb00001231400009d823da800019f05671190a00008b64000120002800010bd400028000103d4000087e20b87e4900003ee30000600003cf500001df280000eb52000180000e3d400006fca000036d480001ee872e1a8180000d30a000180000cbca000063ca000030d5000017e240000bacc000067616a140000b2880001800048000700002a90a5c2803000013fb400030000f000024f300009000022f48000f0000206480000ff9c000097c239085c1e0300000ef3400030000f00001af300009000018f48000f0000166480000af9c00006fc19905dc1403000009f3400009b81cc04ada00018000043d200001fc900000ed3000008e81ae500000cc5000005da80003000004fb40000239a00000fa5000006c4800002da40000128c000015401b9000011282b70094800000328

theorem cut26 (cfg : Conditions G) : Excluded G roots 27 :=
  advance (lo := 26) cfg (cut25 cfg) part26 (by decide +kernel)

def part27 := unpack 0x10c210af109c1089105a1039102610050ff20fd10fa20f8f0f6e0f5b0f3a0f0b0ef80ee50eb60ea30e900e610e320dcb0daa0d970d840d630d500d3d0d0e0ced0cb00c8f0c7c0c690c480c270c140bf30bd20b950b740b610b4e0b2d0b0c0af90ad80ab70a7a0a670a540a410a0409e309c209930980096d094c0939091808f708e408d108a2088f086e083f07f407e107ce07ad077e075d074a0729070806f506d406b30684064706340621060005ed05cc05ab0598058505560543052204f304a80495048204610432041103fe03dd03bc03a903880367033802fb02e802d502a60293028002510222020101ee01db01ba018b016a01570144012300f400d3009600210000
  0x340006800050000a000101e3ff140001f9da000140001f1ca000140001e9ca0000f783cbb4000280003bb14000280003ab140001db0746680008000120000e523892000040000900006f91b9500000e0e36b3400020b08171f587831cc86c16800035fb000070000d000068f7000050000a0000cc632934000193dc0000d3e33a8c60e000062e60000d0000a0000be4e00005ef68000a00005cb500002dfb4000183c5d31689a0000b3cc0001a0002000015a500000abed0000a0000a66e000052f680002bf8a86289340004000080001000009f627509b2800004cf2800025f1400014384a760000e0001e00008fee0001a00008ae5000044f70000d0001a000085c20b94000680001ffb4000103c3e57000024788ca21a07a6e0000a000380000ebdc000077e1cb940000e39a000340000d89a00006be50000a000067ed000032e680001a7062e500003ce0df430760000e0001e00005bee0001a000056c500002af70000d0001a000051c13b140006800012fb400009bc24570000177858a14a0464e0000a00038000083dc000043e0fb1400007b9a00034000070da000037e50000a000033ed000018e680000d702ec5000022e077416660000800012000029209920000400009000011904150000024e07b3000003bda000380007800005fb8000033c0a57000004f3400070000f000006f7000003f80aae000004e6800006f0106019340001ab861d161c4960bcc15200858000003a4

theorem cut27 (cfg : Conditions G) : Excluded G roots 28 :=
  advance (lo := 27) cfg (cut26 cfg) part27 (by decide +kernel)

def part28 := unpack 0xb580b450b320b1f0afe0ab30a920a7f0a6c0a4b0a380a1709da09b909a609930972095f093e090108e008cd08ba08a70894085708360823081007fd07c0079f0762074f072e070d06ec06bd06720651063e062b0618060505e405990578056505440523051004ef04ce04910470044f043c0429040803f503d40397038403630342032102f202d102b0029d028a027702640227020601f301e001cd0190016f0132011f00fe00dd00bc008d006c004b0000
  0x50000a00014000280002ab10000162c57a15905402800029fa400070000f000050f70000f00004ef7000028f89e62683800013392000140005000024fa80005800023fac00012bc48b11a8a00008bc90001c0003000078000d000042f1074406600001ffb800068000f0001800007be1e6076cd00003af7000021f87da1ce38000500001bda80000dbca00006bc5000038e0d1120000a5c25c0888199240000cb50000140002800050000a00005ac4000030b0be82e40b00a000057ec0001c000053ee000028e60000e000026f7000012f300000ab827309018000047a9000022c4000050001400003fea0001600003beb000020f07ac1ca28000a00001ab500000cf940000638a000037c0b92000005b5200002b890001c0003000078000d000012f04741066000007fb800068000f0001800001be066016cd00000af7000009f81da04e380005000003da800001bca00000bc5000008e01110000007a9000002c4800018e04320a200248

theorem cut28 (cfg : Conditions G) : Excluded G roots 29 :=
  advance (lo := 28) cfg (cut27 cfg) part28 (by decide +kernel)

def part29 := unpack 0xb580b450b320b1f0afe0ab30a920a7f0a6c0a4b0a380a1709da09b909a609930972095f093e090108e008cd08ba08a70894085708360823081007fd07c0079f0762074f072e070d06ec06bd06720651063e062b0618060505e405990578056505440523051004ef04ce04910470044f043c0429040803f503d40397038403630342032102f202d102b0029d028a027702640227020601f301e001cd0190016f0132011f00fe00dd00bc008d006c004b0000
  0x50000a00014000280002ab90000162457815905402800029fac00070000f000050f70000f00004ef7000028f89e42683800013396000140004000024fa00004800023fa400012bc48911a0a00008bcb0001c0003000078000d000042f1074407600001ffb800068000f0001800007be1e6076ed00003af7000021f87da1ce38000400001bca00000dbca00006bc5000038e0d1160000a5c25d0888199ac0000cb54000140002800050000a00005ae400003090be02e40b00a000057ec0001c000053ee000028e60000e000026f7000012f300000ab827209018000047ab000022c5000050001000003fe80001200003be9000020f07a41c828000800001a9400000cf940000638a000037c0b9a800005b5600002b8b0001c0003000078000d000012f04741076000007fb800068000f0001800001be066016ed00000af7000009f81da04e380004000003ca000001bca00000bc5000008e01114000007ab000002c5800018e04360a20026a

theorem cut29 (cfg : Conditions G) : Excluded G roots 30 :=
  advance (lo := 29) cfg (cut28 cfg) part29 (by decide +kernel)

def part30 := unpack 0x79b078807750762071706f606e306d006a10680065f064c0639061805e905c805b505a2058105520531051e04fd04dc04830462044f043c041b040803e703aa0389037603550334031302e402c302b0029d027c02690248020b01ea01d701b60195017401450132011f00fe00cf00ae008d006c003d0000
  0x68000d0001a000340000ef03a30e48381680001bfb000070000e00003540d01c000067ed000032e60000d0001c00005fee000030f0b89a00005bcc0001a000380000abdc000057e149b40000a3980003000009bda00004bcd000036e0c742c309c82416000011e94000400009000020f40000900001ef4800010f83f20e920000073980001000006bda000033cd000018d600000de82e4c000016c28000800008000027e800012000023e9000014f04a41044000007f300002000006fb40000339a000017ac00000ed028d8000200007800003fa0000023c0694000002f300000135800000784000009c009ca00004580ab802c5

theorem cut30 (cfg : Conditions G) : Excluded G roots 31 :=
  advance (lo := 30) cfg (cut29 cfg) part30 (by decide +kernel)

def part31 := unpack 0x6b406a10680066d065a063905ee05db05c805a70578056505520531050204c504a404910470044f042e040d03ec03d903b8039703760355033402f702e402d102b002810260024d022c020b01ea01bb019a0187017401530124010300f000cf00ae008d005e003d0000
  0xd0001c000067ed0001a0003c0000c35e000069e19706281783400050000f00002cf5000016f8576a000100003c0000a3d0000053e13ca00000bbc2a70998a00004bcc000140000476a00002272800010fb40000839a00003fac0001000003b2800001c6280000dfb400006b9a000033ac000024d078c18260000b0001e00002beb000016f05296000027ca00016000023ed000010e6800007ea800004b40eb5000006e1400048000f00000af4800005f81309000008e400009000006f6800002f340000135000000fa01ca000000b0a00002f8063802c4

theorem cut31 (cfg : Conditions G) : Excluded G roots 32 :=
  advance (lo := 31) cfg (cut30 cfg) part31 (by decide +kernel)

def part32 := unpack 0x15f215df15cc15b915a6155b15481535152214f314d214bf14ac147d145c141f140c13f913d813a9139613831362133312e812c712b412a112721251123e121d11fc11cd11ac1199117811571136111510d810b710a41091107e106b1020100d0ffa0fe70fb80f970f840f710f420f210ee40ed10ebe0e9d0e6e0e5b0e480e270df80dad0d8c0d790d660d370d160d030ce20cc10c920c710c5e0c3d0c1c0bfb0bda0b9d0b7c0b690b560b430b300ae50ad20abf0aac0a7d0a5c0a490a360a0709e609a909960983096209330920090d08ec08bd08720851083e081d07fc07db07ba07a70794076507440731071006ef06c0069f06620641062e061b060805f505aa05970584057105420521050e04fb04cc04ab046e045b0448042703f803e503d203b1038203370316030302e202c102a0027f026c0259022a020901f601d501b4018501640127010600f100dc00c700b200210000
  0xdfc00040000800010000240002a68a8929d4a62400005000120002800028e8a294000050f9400048000a00009fa27a5000013be50000a4f28389cd28000500014000133ea00009af261ca00028000780004afa800025bc9455000052f936c4b99262b000092e60000d0001a0001208479b400023bca00014000233da000117cd00008de22a8a000113ac0001e00010eaf000086f6000042f2800021354000123a4419064c000082c2000080001000020000480004058ff23f28fa480000a00024000580003d58f328000078f280009000160000ed63aca00001d3ca0000f7e3bf0e7a50000a0002c0001c3d60000e3e37b9400058000f00006cf5800036f8d6ab00007cf1c986e31a8540000d3cc0001a0003400019d06636800032f940002800031fb400018b9a0000c9c30d94000183580003c0001795e0000bbec00005ce580002deac0001a345f3168980000b384000100002000040000f000057b15a8555150500001400050000b000051b1429000009fe5000140002c000136c4ca4000025f9400014bc4ee12b4a000140004000023fa0000123c4662800080001e000087e8000044f109500000a7e24b88a4208a4000103980003c0000f95e00007bec00003ce400001dea000068000d00003940e09a00006fe50000a00006bed000034e680001b706705000032d600001fe8746189300000c308000240004800090001e00005d616d058a158a400028000a00016000051613d2400009bca000280005800012584749000022f2800014f84bc10e9400028000900001ef480000ff83ac5000120003c00006bd2000037e0caa40000abc2070708181400000bf30000780000aabc000053d8000027c9000012d48000d0001a00002080793400003bca00014000033da000017cd00000de02a4a000013ac000016d044c0826000003e100073e003bf001ff800f7c0002ab081b16282f901a005701180350080800000367

theorem cut32 (cfg : Conditions G) : Excluded G roots 33 :=
  advance (lo := 32) cfg (cut31 cfg) part32 (by decide +kernel)

def part33 := unpack 0x11881175115411411120110d10fa10d910aa105f103e102b100a0fe90fd60fb50f940f650f440f310f1e0f0b0eea0ead0e8c0e790e580e370e240e030de20da50d840d710d5e0d4b0d0e0ced0cda0cc70ca60c930c720c5f0c3e0c1d0bd20bb10b9e0b8b0b6a0b570b360b230b020ae10a960a750a380a250a0409e309c20993094809270914090108e008b10890087d085c083b081a07eb07ca07a9079607830762074f072e071b070806e706b8066d064c0639061805f705d605b505a205810560053f051e04e104c0049f048c047904660429040803f503e203c103ae038d037a0359033802ed02cc02b902a6028502720251023e021d01fc01b1019001530140011f00fe00dd00ae008d006c00210000
  0x80001e00010fe80001400010bea000140003c00020bd4000107e40c28000223c86a2124802400003ff14000500003ec280001f3d0000380001ebdc0000f3c800007be1e2900000efa500010000280005000039c280001d687491c8900000e3ed0001c0000dfee00006ee68000e00006cf7000035f340001c386d31a89a0000d3a500010000280004800033d0cd232920000193da000200007800030fa0000500002ffa8000780002ec28000173d20000c5e3050bd22d92000016b9a00020000780002bfa0000500002afa80007800029c2800014bd20000b1e2b50a92289200001439a0000c7c2ce09f6d0001000009bea00004ce5000025ea000013b44a9280003f68ed234209205000048c20000a0001e00008bea000046f11214000087c800008000083ed000040e680001fea000010b43ea400001ee140000f2ca00020000480001cfa0000500001bfa8000500009000034f500001af8670a00003af0e283690c890000063cb0001800005e6c00002ef6800016f340000b356000300000a898000053ed000028e6800013eac0000c342b30989600004b85000024b200008000140002400008a82190809000003fed000100003c000073d00002800006bd40003c0000621400002fe900001df06e81990589000002bcd000100003c00004bd000028000043d40003c00003a1400001be9000013f04680f903090000017cd00001ee05300ab680008000008f5000003f2800001b50000013a02c900000130a00000765000047b0ee42350080800000347

theorem cut33 (cfg : Conditions G) : Excluded G roots 34 :=
  advance (lo := 33) cfg (cut32 cfg) part33 (by decide +kernel)

def part34 := unpack 0x11881175115411411120110d10fa10d910aa105f103e102b100a0fe90fd60fb50f940f650f440f310f1e0f0b0eea0ead0e8c0e790e580e370e240e030de20da50d840d710d5e0d4b0d0e0ced0cda0cc70ca60c930c720c5f0c3e0c1d0bd20bb10b9e0b8b0b6a0b570b360b230b020ae10a960a750a380a250a0409e309c20993094809270914090108e008b10890087d085c083b081a07eb07ca07a9079607830762074f072e071b070806e706b8066d064c0639061805f705d605b505a205810560053f051e04e104c0049f048c047904660429040803f503e203c103ae038d037a0359033802ed02cc02b902a6028502720251023e021d01fc01b1019001530140011f00fe00dd00ae008d006c00210000
  0x90001e00010fe90001400010bea000140003c00020bd4000107e40ca8000223c86a2120802480003ff14000500003eca80001f3d2000380001ebdc0000f3c900007be1e2920000efa500012000280005000039ca80001d687481c8920000e3ed0001c0000dfee00006ee68000e00006cf7000035f340001c386d31a89a0000d3a500012000280004000033d0cd032924000193da000240007800030fa4000500002ffa8000780002eca8000173d00000c5e3050bd02d92400016b9a00024000780002bfa4000500002afa80007800029ca800014bd00000b1e2b50a90289240001439a0000c7c2ce09f6d0001200009bea00004ce5000025ea400013b44a8280003f68ed034209205000048c20000a0001e00008bea000046f11254000087c900008000083ed000040e680001fea400010b43ea480001ee140000f2ca00024000400001cfa4000500001bfa8000500008000034f500001af8672a00003af0e283680c892000063cb0001800005e6c00002ef6800016f340000b356000300000a898000053ed000028e6800013eac0000c342b30989600004b85000024b200009000140002000008a82180809200003fed000120003c000073d20002800006bd40003c0000625400002fe800001df06e81980589200002bcd000120003c00004bd200028000043d40003c00003a5400001be8000013f04680f803092000017cd00001ee05300ab680009000008f5000003f2800001b52000013a02c100000130a00000765000047b0ee02350080800000347

theorem cut34 (cfg : Conditions G) : Excluded G roots 35 :=
  advance (lo := 34) cfg (cut33 cfg) part34 (by decide +kernel)

def part35 := unpack 0x1672165d164816351622160f15e015bf15ac158b156a155715441515150214e114b2146714461433142013ff13ec13cb13aa136d134c132b1318130512e412b5129412731260124d121e120b11ea11bb119a1179112e110d10fa10d910c610a510841055103410130ff20fdf0fcc0f9d0f7c0f690f480f270ef80ed70eb60e950e820e610e400e1f0e0c0deb0dca0d9b0d880d670d460d250d040cd50cb40ca10c800c5f0c3e0c1d0bfc0bcd0b820b610b4e0b3b0b280af90ad80ac50aa40a830a700a5d0a2e0a1b09fa09cb0980095f094c09390918090508e408c30886086508440831081e07fd07ce07ad078c0779076607370724070306d406b3069206470626061305f205df05be059d056e054d052c050b04f804e504b60495048204610440041103f003cf03ae039b037a035903380325030402e302b402a10280025f023e021d01ee01cd01ba0199017801570136011500e6009b007a00210000
  0x107c0087e0045f000120003c000780005519520f0000a8f48000a0000a645000052fa400078000f0000a3e28b5e00028000283d4000143e4faa40002afca7829149e2480004ef2000068000f00009af68000e0000980700004bfb400026fc9932581a00012bc9000094d40000a0001e000123ea000092f2411400011fc900008ed48000f0001e000119c45ebc0005000044fa800022bc8854000043f2400021b52000139a49c91aa42920000213080003800020bdc00038000203dc0000ffc5000081e1f8d40000fbab00007cc580003dd9000040000900007991e0900000efed0001c0000ebee000074e680003b70e66d000072d2000038e280001c2d4000200001ba500000dac500006cf68000e00006af7000034f340001af868768000b000066c5800032fb40001939a0000c7a5000067d18a880000c38a0001c0000bfee00005ee280002eeac000173160000b76a000060b1691400010763d50dea2c8100001628e0002400078000f00005531501e0000a7e9000140000a2aa000050f48000f0001e00009dc26ebc0005000025fa8000133c4a4480002b78a5027a09249000048e40000d0001e00008bed0001c0000860e000042f680002378886208340001039200007fa8000140003c0000f3d400007be1daa80000eb92000073a90001e0003c0000df836d78000a000034f500001af86688000032e4800018ea400011f43e90e103024000017e140007000016fb80007000015fb80000ab88000059c149a80000a35600004f8b000026b2800080001200004921192000008bda00038000083dc00003fcd000021e078da00003ba500001cc500000dda8000580000ce2c0000628a00002fed0001c00002bee000014e680000b70264d0001000002328000010f6800007f3400003b4a000025a06b10000033140003800002bdc000013c4000008d5800003e2c00001ad4000017602aa80000bac25a06900402800001d1c0002ba8ad92b205750090e00000326

theorem cut35 (cfg : Conditions G) : Excluded G roots 36 :=
  advance (lo := 35) cfg (cut34 cfg) part35 (by decide +kernel)

def part36 := unpack 0xffc0fe90fc80fb50f940f810f600f150ef40ee10ece0e9f0e7e0e6b0e4a0e290dfa0dd90dc60da50d840d630d420d2f0d0e0ced0ccc0cb90c980c770c480c350c140bf30bd20bb10b820b370b160b030ae20acf0aae0a8d0a5e0a3d0a1c09fb09e809d509a60985097209510930090108e008bf089e088b086a08490828081507f407d307a407910770074f072e070d06de06bd06aa0689066806470626060505d6058b056a05570544051504f404e104c0049f048c046b044a040d03ec03d903b803970376035503420321030002df02be02810260024d022c020b01ea01c901a80187017401530132011100f000cf00ae0071005000210000
  0x9000140000f7e9000140000f3ea000140000efea00007cf1ea87851d8d20000ebc800012000280001ce87234800038fb40007000037fb80001bb9a0000e1c368340001b3500002c0001ab160000d3ed000068e6800033ea00004800032d24000191ca0000c7ed0001c0000c3ee000060e680003170be2d000160000bb8b00005cf680002df3400016b4a0000bda2ca200001d346b51990582400002be10000700002afb80007000029fb800014b8a0000a9c289200001435600009f8b00004eb200009000140000994259a400012bda00038000123dc00008fcd000049e1189a00008ba4000044c4000021da00004800020d24000101ca00007fed0001c00007bee00003ce680001f7076cd000160000738b000038f680001bf340000db4a000075a1ac100000d310000380000cbdc000063c5000030d5800017e2c0000bad0000067616a2000015ac4d810942c02000015d1c00050000b000029b0a05400004fe90001c00004bee000024e48000e000022f7000010f2400009b8235080d200003fa80001c00003bee00001ce400000dea400006b1200038000063dc00002fc8000016d480000ae2400007b0195050900000276400010000023ed000010e6800007e9000003b1200001b6900000ca40000800000af6800004f340000234800000f89000006b4800002d2000004a80b5010080000072700002a90094e00000306

theorem cut36 (cfg : Conditions G) : Excluded G roots 37 :=
  advance (lo := 36) cfg (cut35 cfg) part36 (by decide +kernel)

def part37 := unpack 0x105f104c1039100a0ff70fd60fc30fa20f8f0f6e0f230f020eef0edc0ead0e9a0e790e660e450e320e110dc60da50d920d710d5e0d3d0d2a0d090cf60cd50c8a0c770c560c430c220bf30be00bbf0bac0b8b0b5c0b1f0b0c0af90aca0aa90a960a830a540a330a200a0d09ec09cb09b80997098409630950093d092a08ed08da08b908a60885084807ef07dc07c9079a0787076607370724071106e206cf06ae067f066c065906380617060405e305d005af059c0589057605390526050504f204d10494043b04280415040203d303b2039f038c035d033c0329031602e702d402b302a0027f0242022f021c020901cc01b9019801850164012700ce00210000
  0x58000c000180000fc63e83c000600003de34000680003c83c000680003b9bc0001f3c7ad1e20762700003afac00060000c00007331c81e000300001c31c000380001b81e000380001b0de0000e3e37f0db0359340001abd6000340001a35c0003800019b9a0003c000190de0003c0001881e0000cfc32e8c7030930000680002feb8000700002efb400017bc5cd60000e00005ae68000e000058f680002cf8afcc000060f16f856d58000f000120000a862983c00014bd60003c0005000028189e0f00004ef58000c0001e0000966f00004af60000f000048f60000f000046f60000f0001200024000113043a109520003c000103d40003c0000fbd2000083e1fd07b2c00004cf126c47a11643c16000060001e00007461c83c000300001bf980000e3c3685800070001e00006861983c0003800018f9c0000cbc30858000c0001e00005a0f00002cf60000f00002af60000f000028f60000f0000c0001800009b02570914c0003c00008bce0003c000083cc000047e10b83ecc00002ef0aec29709d81e160000c0001e0003c00006fc1ad700000cfb000078000f000017f05b9a00002bec0001e0003c00004d412078000f000010f58000f00000ef5800008f81fc06eb00007800060000c0000176053812a60001e00000fe70001e00000be6000008f019c046580000e7831c0a68190019300001ffc74e1a7455c14684d90ee03570bd81d200856000003c5

theorem cut37 (cfg : Conditions G) : Excluded G roots 38 :=
  advance (lo := 37) cfg (cut36 cfg) part37 (by decide +kernel)

def part38 := unpack 0x158715741561154e153b15281515150214c514b21491142a140913f613e313c213931372135f133e131d130a12f712d612c312a2126512521231121011e1119611751162114f113c11291116110310f010b310a0107f10180ff70fe40fc30fa20f8f0f7c0f5b0f2c0f0b0ef80ee50ec40eb10e900e530e400e1f0dfe0dcf0d840d630d500d3d0d1c0d090ce80cd50cc20caf0c800c6d0c4c0be50bc40bb10b9e0b7d0b4e0b2d0b1a0af90ad80ac50ab20a910a7e0a5d0a200a0d09ec09cb099c09510930091d090a08e908d608b508a2088f087c084d083a081907b20791077e075d073c0729071606f506c606a50692067f065e064b062a05ed05da05b905980569051e04fd04ea04d704b604a304820461044e042d041a03f903d803a9035e033d032a030902e802c702b402930280025f023e020f01ee01cd01ba0199018601650144011500f400d3008800210000
  0x25f800060000c0001c000300009000120002800028b4a1a280d20001c0002790e00014d852d949451b93e84e818000273da00024000700004cfb800026bc984480004bf34000700004afb80002539a000240007000048fb80007800047fa400024bc90d2391200038000233dc000117c900008de22a5a000137c4b51272448b40002234a000180003000070000c00028000500009000082d206480350000700007e43800043610b6424906e3fa0fa0600007cf68000e00007af700003cf3400050000e000076f700003bf8ea8a000074e68000a0001c0000e3ee0001e0000dfea000072f1c346e450000e00006cf7000035f240001b786aa680003df0f1439c8d22d000068d280006000180000cba6000160000c7a60000c00024000500003050be690000e0000bba6000066d193062b185c5e41700c0000b7ed0000c00038000163dc0000b3e2ba1800015b9a00038000153dc0000a7cd0000c00038000143dc0003c00013bcc0000a3e27e89a860001c000097ee00004ae30000267092cd00005ae155c5261205a00008fa50000e000300001134e0002c00010b4e0001c00048000a00003fa0f8d2000180000f34e00008ba21e083620307a81d81c0000ebda000380000e3dc00006fcd0000e000380000d3dc00006be19a1c0000cb9a0001c0007000017fb80007800016f9c0000c3c2ed0b10e000380000abdc000053c600002be0a1da000073c1b3862c138b400009b4a000300007800011fb0000780001083c000083d80003c000078de00018000071cc000037e500001df06a18000049e11583f00c930000063960003000005bda00002bcd000014d58000f000012078000600001073000007f94000047c0e25800006f30000033580003c000028de00018000021cc00000fe5000009f01a1600000bcc000004d600000be827805c0064b0000a7d21e8679119c2560090a00000384

theorem cut38 (cfg : Conditions G) : Excluded G roots 39 :=
  advance (lo := 38) cfg (cut37 cfg) part38 (by decide +kernel)

def part39 := unpack 0x1314130112ee12db1290126f125c1249121a11f911d811c511a411831170115d113c110d10ec10d910c610a5107610550ffc0fdb0fc80fb50f940f810f600f230f020eef0ece0ead0e8c0e5d0e3c0e290e160df50de20dc10d840d630d500d2f0d0e0ced0cbe0cab0c980c770c480c270c060be50bb60b790b660b450b240b030af00acf0aae0a7f0a6c0a4b0a2a0a0909e809b909980985096409430922090108e008b1089e087d085c083b0828080707e607b707a4078307620741072006f106d006bd069c067b065a0639061805e905d605b5059405730560053f051e04ef04dc04bb049a047904580429040803f503d403b30392037103500321030e02ed02cc02ab0298027702560227021401f301d201b1019001610140012d010c00eb00ca00a9008800590000
  0xd0001a00034000680004a612684919220d000090f60000e0001c00011ca468b8000233da000117cc00018000113ed000088e68000d0001c00010bee000086f2101a000107cc0001a00038000203dc000103e3f9b40001fb9800011fc45690e84118fa0c00007cd5800060000e0000f3e60000e0000efe700007af1e1c760300003af300002800039fb40001cb9a0000e3ac000074d1c0180000df8b0000c000140001b3cc0001c0001abce0000dbe35b8d2a6000068e600005000066f6800032f34000193580000cfa319b000030000f000060f3000030f8bee600005ee600002eeb00001730a0000c582dc2c0001ef06e81689600018000161cc0000ae4a000056f68000e000054f7000029f34000157852868000b000050c5800027fb400013b9a00009baa000051d1324a000097890001c000093ee000048e5000023eac00011b1600008b6900004ab1115200018000109cc00008249000040f68000e00003ef700001ef340000ff83c868000b00003ac580001cfb40000e39a00006fa900003bd0da8a00006b8a0001c000067ee000032e4800018eac0000c31600005f6a000034b0b954000240000b2920000570700002af68000e000028f7000013f340000a7826268000b000024c5800011fb400008b9a000043a7000025d0818a00003f860001c00003bee00001ce380000deac00006b160000336600001eb0614c0002400005a9200002b06000014f68000e000012f7000008f3400004f810268000b00000ec5800006fb40000339a000017a600000fd029ca000013870001c00000fee000006e3000002eac0000131600000767000008b0094e0000b3621d05b20bb802c4

theorem cut39 (cfg : Conditions G) : Excluded G roots 40 :=
  advance (lo := 39) cfg (cut38 cfg) part39 (by decide +kernel)

def part40 := unpack 0xb160b030af00add0aca0ab70aa40a670a540a3309cc09ab0998098509640951093008f308d208bf08ac088b0878085708360823080207b7079607830770074f073c071b06fa06e706c6067b065a06470626060505f205d105b005810528050704f404e104c004910470045d043c041b03fa03cb03aa0397037603630342031302f202d102b0029d028a025b0248022701f801d701c401a3018201610132011f00fe00dd00bc009b006c00210000
  0x180003000070000c0002400048000a000052b146850348000700004e5380002b78abc2a50a6e27a89a0600004cf2800060000e000093e60000e00008fe700004af121c4603000022f1400030000f000042f30000f0000401780001ff98000780001ef9c00010fc41e0f9c3c0300001df1400038000f000038f38000f0000361780001af9c0007800019f980000e7c37e0d183203800018f140005000017c940000bbd2000380000b3dc000057c900002de0a952000097c224874e18305285000028d58000c0001e00004bec000026f090d8000047c90001e000043e5000020e600000feb000008b41e5480000ee2c000780000dabc000780000cfa800006bc183480000bf3000005b5800002b8b0001e0003c00004ec125480009000010f4800008f81e4a00000ee60000a00000cf6800005f3400002b5800001ba04c300007800003fa800001b9800000bac000004c480000460072b000027c07281490085600000364

theorem cut40 (cfg : Conditions G) : Excluded G roots 41 :=
  advance (lo := 40) cfg (cut39 cfg) part40 (by decide +kernel)

def part41 := unpack 0xb160b030af00add0aca0ab70aa40a670a540a3309cc09ab0998098509640951093008f308d208bf08ac088b0878085708360823080207b7079607830770074f073c071b06fa06e706c6067b065a06470626060505f205d105b005810528050704f404d304c0049f0470044f042e040d03fa03e703c603970376036303420321030002d102b0029d028a025b0248022701f801d701c401a3018201610132011f00fe00dd00bc009b006c00210000
  0x180003000070000c00028000500009000052b146450350000700004e5380002b78abc2a48a6e27a89a0600004cf2800060000e000093e60000e00008fe700004af121c4603000022f1400030000f000042f30000f0000401780001ff98000780001ef9c00010fc41e0f9c3c0300001df1400038000f000038f38000f0000361780001af9c0007800019f980000e7c37e0d183203800018f140004800017d140000bbd4000380000b3dc000057ca00002de0a954000097c225074e18305285000028d58000f000026578000f000024f4800012f8466a000022e6000010eb00000831600030000780000efb000007bc1c3600000df28000780000cf940000639800002fac00001ad0595400002b8b0001e0003c00004ec12550000a000010f5000008f81e4900000ee60000900000cf6800005f3400002b5800001ba04c300007800003fa800001b9800000bac000004c480000460074b000027c07e81490085600000364

theorem cut41 (cfg : Conditions G) : Excluded G roots 42 :=
  advance (lo := 41) cfg (cut40 cfg) part41 (by decide +kernel)

def part42 := unpack 0x1719170416ef16dc16c916b616951682166f165c162d161a15f915921571155e154b152a151714f614d514c214a1145614351422140f13ee13db13ba139913861365131a12f912e612d312b2129f127e12411220120d11ec11cb11b811971176114710ee10cd10ba10a7108610571036102310020fe10fc00f910f700f5d0f3c0f290f080ed90eb80e970e760e630e500e210e0e0ded0dbe0d9d0d8a0d690d480d270cf80ce50cc40ca30c820c610c320be70bc60bb30ba00b8d0b6c0b590b460b330b040af10ad00a690a480a350a220a0109ee09cd09ac09990978092d090c08f908e608c508b208910870085d083c07f107d007bd07aa078907760755071806f706e406c306a2068f066e064d061e05c505a405910570055d053c050d04ec04cb04aa04970484046304340413040003df03be039d036e034d033a032702f802e502c40295027402610240021f01fe01cf01bc019b017a01590138010900be009d008800210000
  0x9be0051f0029f800060000c000300002bb580001800048000a0000aba2a8d20001c0002a2cc000161e57f15b6563952a5381800029bca000180007800051f9800078000508bc000283cc0003c00027bce000149e51593ee4e8180002738a00018000780004cf98000780004b8bc00025bcc0003c000253ce000135e4c592ae4981800024b8a000240005000047fa40005000046fa8000243c8ea230d2000117c50000e000112c5000088f30000e000086f7000042f1800021f88453000052f137448c914c41a1400020b5600030000780003ffb0000203c7e0600003ef18000780003df940001eb980000f3ac00007cd1e14c0000ef8b0001e0000eaaf0001e0000e7e7000074f1c80c0000e3cc000070d6000037e2c00078000f00006db1b14c000180001abcc0000d7e34c1c0001a3980001c00019bda0000cbcd000064d6000033e8c64c0001e0000c3e7000060e600002feb000017b0c0000c582eb2c00020707671b985c1580002dd90000380007000180000afac0000e00024000500002a50a6690000c0000a367000059f163856b15585251400e00009fe50000e0003c000133ce0003c0001285e000093e70001e00008fe600004df12ec4861180e00008bc50000e0003c00010bce0003c0001005e00007fe70001e00007be6000043f106c3e60f00e000077c500012000280000e3d2000280000dbd4000073e1bd06a69000034e28000600003272800018f9c0007000017fb80000bb8e000061c16a9c00013b844a0ea43370b10a000057ab0001e000052af0001e00004fe6000028f0980e00004bcc000024d6000011e2c00060000f000020f6000010f83e0c00001ee38000f00001cf280000df3000006b5800003ba0ca9c000063160003c000780000b582aa70000e000027e7000014f04a0c000023cc0000c00001fed00000ee6800006eb000004340c260000f00000af3800004f300000235800000f8600000bc019d6000055811382ec028ac000012c8004ff0000b3b2ca8b19169c0360094800000348

theorem cut42 (cfg : Conditions G) : Excluded G roots 43 :=
  advance (lo := 42) cfg (cut41 cfg) part42 (by decide +kernel)

def part43 := unpack 0xfdb0fc80fb50f940f570f360f230f020ee10ece0ead0e8c0e790e580e370e240e030de20db30d680d470d340d210d000ced0ccc0c8f0c6e0c5b0c3a0c190bf80be50bc40ba30b820b450b240b110af00acf0abc0a9b0a7a0a4b0a2a0a170a0409d509b4099309720951092208e508c408b1089e087d086a0849080c07eb07d807b70796077507620741072006ff06c206a1068e066d064c062b060a05e905ba05990586057305600523050204ef04dc04bb04a8048704740453043203e703c603b303a0037f036c034b0338031702f602ab028a024d023a021901f801d701a80187016601530132011100f000cf00ae008d005e00210000
  0x4800090000e0000f2c900007b71e98783480003bf98000700003afb80001d38c000180001cbd20000e3c90000e0000df2600006ef48000e00006cf7000035f240001b786a6480003b70e723838d206000068d280009000180000cbec000180000c7ec000066f191c6234800030f18000300002ffb000017b980000bba90000c0000b7ec00005ae600002cea400018345c71600c0000af850000c0000aae5000054f58000e000052f7000028f2c00014f850a5800027ea800078000f00004de1335e000097eb00004ae6000024eb00001231400009d823da800019f05671190a00008b64000120002800010bd400028000103d4000087e20b87e6900003ee30000600003cf500001df280000eb52000180000e3d400006fca000036d480001ee872e1a8180000d30a000180000cbca000063ca000030d5000017e240000bacc000067616a140000b2880001800048000700002a90a5c2803000013fb400030000f000024f300009000022f48000f0000206480000ff9c000097c239085c1e0300000ef3400030000f00001af300009000018f48000f0000166480000af9c00006fc19905dc1403000009f3400009b81cc04ada00018000043d200001fc900000ed3000008e81ae500000cc5000005da80003000004fb40000239a00000fa5000006c4800002da40000128c000015401b9000011282b70094800000328

theorem cut43 (cfg : Conditions G) : Excluded G roots 44 :=
  advance (lo := 43) cfg (cut42 cfg) part43 (by decide +kernel)

def part44 := unpack 0x105f104c1039100a0ff70fd60fc30fa20f8f0f6e0f230f020eef0edc0ead0e9a0e790e660e450e320e110dc60da50d920d710d5e0d3d0d2a0d090cf60cd50c8a0c770c560c430c220bf30be00bbf0bac0b8b0b5c0b1f0b0c0af90aca0aa90a960a830a540a330a200a0d09ec09cb09b80997098409630950093d092a08ed08da08b908a60885084807ef07dc07c9079a0787076607370724071106e206cf06ae067f066c06590646061705f605e305d005a10580056d055a052b051804f704e404c3048604730460044d041003fd03dc03c903a8036b031202ff02ec02cb02aa0297027602630242022f021c020901cc01b9019801850164012700ce00210000
  0x58000c000180000fc63e83c000600003de34000680003c83c000680003b9bc0001f3c7ad1e20761700003afac00060000c00007331c81e000300001c31c000380001b81e000380001b0de0000e3e37f0db0358b40001abd6000340001a35c0003800019b9a0003c000190de0003c0001881e0000cfc32e8c70308b0000680002feb8000700002efb400017bc5cd60000e00005ae68000e000058f680002cf8afcc000060f16f856d58000f000120000a862983c00014bd60003c0005000028189e0f00004ef58000c0001e0000966f00004af60000f000048f60000f000046f60000f0001200024000113043a109d20003c000103d40003c0000fbd2000083e1fd07b2c00004cf126c47a11643c26000040001e00007461c83c000200001bf900000e3c3685800050001e00006861983c0002800018f940000cbc30858000c0001e0003c0000b7c2cd7000015fb000078000f000029f0a39a00004fec0001e0003c000095c24078000f000022f58000f000020f5800011f843c0feb00007800040000800003b60e3836a40001e000033e50001e00002fe400001af061416458000177855c13683d00a8b000060000f00001207800008fb00007800007fb00007800006fb0000780004000080000178053812a40001e00000fe50001e00000be4000008f01940446000009f82160728188019300001ffc74e1a7455c14684d90ee03550bd014200856000003c7

theorem cut44 (cfg : Conditions G) : Excluded G roots 45 :=
  advance (lo := 44) cfg (cut43 cfg) part44 (by decide +kernel)

def part45 := unpack 0x717070406f106de06af069c06890668064705ee05cd05ba05a70586055705360523051004ef04c004ad048c046b04580437041603e703b8037b0368034703340321030002d102a20281026e024d022c020b01dc01c901a80195018201610132010300e200cf00ae008d006c003d0000
  0x58000b0001e000380000d7c34e58000b00008000062a40000308580001bf86dc19e0650178ac0000bbda000380007800015fb80000b3c2a07000014f3400070000f000026f7000013f84a6e0000a00004685000022f20000e000020f700000ff1000008781e52000012703b0d00002de0a201c168000f00001a07800040001e00002fe4000018f05948000033e0a8a8000053920002800004bda000023cd000010d4800009e81ec90001e00001a0f000080003c00002bc8000017e04a90000033c0814800003f280004800002fb40000139a000007aa000006d00994000037a07500327

theorem cut45 (cfg : Conditions G) : Excluded G roots 46 :=
  advance (lo := 45) cfg (cut44 cfg) part45 (by decide +kernel)

def part46 := unpack 0x154715341521150e14fb14e814d51498148514641451143013c913a81395138213611332131112fe12dd12bc12a91296127512621241120411f111d011af118011351114110110ee10db10c810b510a2106510521031101e0ffd0f960f750f620f410f200f0d0efa0ed90eaa0e890e760e630e420e2f0e0e0dd10dbe0d9d0d7c0d4d0d020ce10ccc0cb90ca60c850c720c510c3e0c2b0bfc0be90bc80ba70b940b730b0c0aeb0ad80ac50aa40a750a540a410a2009ff09ec09d909b809a5098409470934091308f208c30878086508440831081e07fd07ce079f077e076b074a0729070806d906aa0697068406630650062f061c060905da05c705a605850572055104ea04c904b6049504740461044e042d03fe03dd03ca03b70396038303620325031202f102d002a1025602430222020f01fc01db01ac017d015c01490128010700e600b7008800210000
  0x2cf80004000080001400048000900014000143a50513e690000a00013ac40000a000136c50000a4c28eca2a27989c526808000133ed000120003800025bdc00012fe4ab240002539a0003800024bdc000123cd000120003800023bdc0003c000233d200011fe46e916c90001c000113ee000088e4800045710f2d000098e24e89092189a00010ba7000080001000028000a000140002400020347f91f8d4000140001f188000140001e98a000107841590323eb0f6a3c8100001e3da000380001dbdc0000ebcd00014000380001cbdc0000e7e38b280001c39a000280007000036fb80007800035fa80001bbc6cd1a994000380001a3dc0000cfc9000069e19a9a0000efc3a50df2329340001934e005bf0000800030000183480002c00017b4800024000500002e50b669000160000b38b0000586200005000056d2000030e8bf82ed8b4c2ba8aa04000054f6800040001c0000a3ee000052f1418800009fcd0001c00009bee00004ce6800040001c000093ee0001e00008fe400004af123446620000e000044f7000021f1000011784246800029f09ca25a0824d0001e00007e6f000120003c0000f3d200007be1dd240000fbc3a8280001cf10000280001bfb40000db9a00006ba4000038d0d188000081a19b1c00028000c000030d28000b00002ed280009000140000594159a40005800014e2c0000a18a0001000009b4a000063a17e05b615304e812814000093da0003800008bdc000043cd0000a0003800007bdc00003fe0eb140000739a00014000700000cfb8000780000bf9400006bc18d0598a00038000053dc000027c4000015e0495a000047c10283680893400078000079bc00048000f00000cf4800006f8174900000ef02a08000013c50000800000fed000006e6800002e94000023404628000086806c70000a5d212863918983250090e00000386

theorem cut46 (cfg : Conditions G) : Excluded G roots 47 :=
  advance (lo := 46) cfg (cut45 cfg) part46 (by decide +kernel)

def part47 := unpack 0xd680d550d420d2f0ce40cc30cb00c9d0c6e0c4d0c2c0c190bf80bd70bc40bb10b900b610b400b2d0b1a0af90aca0aa90a500a2f0a1c0a0909e809d509b40977095609430922090108e008b10890087d086a08490836081507d807b707a4078307620741071206ff06ec06cb069c067b065a0639060a05cd05ba05990578055705440523050204d304c0049f047e045d043c040d03ec03d903b80397037603550334030502f202d102b0028f027c025b023a020b01f801d701b60195017401450124011100f000cf00ae008d006c003d0000
  0xd0001a00034000680003460cec3318ca0d000064f60000e0001c0000c4e30938000183da0000bfcc000180000bbed00005ce68000d0001c0000b3ee00005af1601a0000afcc0001a00038000153dc0000abe299b400014b980000c7c2f68b6c2b18a20c000050d5800040000a00009be40000a000097e500004ef13144a02000024f300003800023fb400011b9a00008bac000048d110180000878b0000800014000103ca000140000fbc8000083e1fb87aa400003ce60000700003af680001cf340000e358000077a1b9b000020000f000034f200001af866a4000032e6000018eb00000c30e00006d817c2c00013f04280b856000100000b1480000562a00002af68000e000028f7000013f340000a7826868000b000024c5800011fb400008b9a000043aa000025d0824e00003f890001c00003bee00001ce500000deac00006b160000336900001eb061d2000100000594800002a29000014f68000e000012f7000008f3400004f810868000b00000ec5800006fb40000339a000017a900000fd02a8e0000138a0001c00000fee000006e4800002eac000013160000076a000008b009d400005b60bd00326

theorem cut47 (cfg : Conditions G) : Excluded G roots 48 :=
  advance (lo := 47) cfg (cut46 cfg) part47 (by decide +kernel)

def part48 := unpack 0xc810c6e0c5b0c480c270bdc0bbb0ba80b950b740b450b240b110afe0add0aca0aa90a6c0a4b0a380a250a0409d509c209a109800951093e092b090a08db08c808a70886085707fe07dd07ca07b70796076707460733071206f106d006a10680066d064c0639061805e905c805a70586057305600531051e04fd04ce04ad049a047904580437040803f503d403b303920371034202f702e402c302a20281026e024d022c01fd01ea01c901a80187016601370116010300e200c100a0007f005e002f0000
  0x120001c00050000a00005e75000030d0c0e2fa8ba6900005cf20000c0001e0000b3ec00005af163580000afc40001200028000153d20002800014bd40000abe29d0a269000050e20000e0001e00009bee00004ef1309c0003800012bdc000093c700004be121c8000380007800022fb800011bc44670000e000042f7000020f1400010f840b200002df0ad627b88ea1f8100000fb5600030000780001dfb00000f3c3a0600001cf10000780001bf900000db9800006bac000038d0d1c80000678b0001e000062ef0001e00005fe5000030f0b80800005bcc00002cd6000015e2c00078000f000029b0a1c80001000009bc800004fe12c14000093980001400008bda000043cd000020d6000011e83e2c0001e00003be500001ce600000deb000006b0800003d80ca2c0000f703250a9018258000b000016c580000aa1c000053da0003800004bdc000023cd000013e040da0002400003a9200001bed00000ce6800005e9c00003f40a82800004e100007000003fb800001b8a00000bab000004c5800001d90000022c027200000bd802e6

theorem cut48 (cfg : Conditions G) : Excluded G roots 49 :=
  advance (lo := 48) cfg (cut47 cfg) part48 (by decide +kernel)

def part49 := unpack 0xc810c6e0c5b0c480c270bdc0bbb0ba80b950b740b450b240b110afe0add0aca0aa90a6c0a4b0a380a250a0409d509c209a109800951093e092b090a08db08c808a70886085707fe07dd07ca07a90796077507460725070406e306d006bd069c066d064c0639061805f705d605a70586057305600531051e04fd04ce04ad049a047904580437040803f503d403b303920371034202f702e402c302a20281026e024d022c01fd01ea01c901a80187016601370116010300e200c100a0007f005e002f0000
  0x120001c00050000a00005e75000030d0c0e2fa0ba6900005cf28000c0001e0000b3ec00005af163580000afc50001200028000153d20002800014bd40000abe29d0a269000050e28000e0001e00009bee00004ef1309c0003800012bdc000093c700004be121ca000380007800022fb800011bc44670000e000042f7000020f1000010f840b280002df0ad627b88e81f8140000fb560003c0000f1de0003c0000ebc8000077e1c8140000e39800006fac000036c58000c0001e000067ec000034f0c818000063c50001e00005fe500002ee6000016eb00000c342c72800015e2c00078000f000029b0a1ca0001400009bca00004fe12c10000093980001000008bda000043cd000020d6000011e83e2c0001e00003be500001ce600000deb000006b0800003d80caac0000f703550a9018258000b000016c580000aa9c000053da0003800004bdc000023cd000013e040da0002400003a9200001bed00000ce6800005e9c00003f40a82000004e140007000003fb800001b8800000bab000004c5800001d94000022c027280000bd802e6

theorem cut49 (cfg : Conditions G) : Excluded G roots 50 :=
  advance (lo := 49) cfg (cut48 cfg) part49 (by decide +kernel)

def part50 := unpack 0x161115fe15eb15ca15b7159615831562151714f614e314c214a11480146d145a14391426140513e413d113b0136513441331131e12ef12dc12bb129a126b12581237121611f511c611b311921171115e113d111c10ed109410731060104d102c0ffd0fdc0fc90fa80f870f660f370f160f030ee20ecf0eae0e7f0e5e0e3d0e1c0e090df60dc70db40d930d640d430d300d0f0cee0ccd0c9e0c8b0c6a0c490c280c070bd80b8d0b6c0b590b460b250b120af10ade0abd0a720a510a3e0a1d09fc09db09c809b5099409810960093f092c090b08c0089f088c0879084a0837081607f507c607b30792077107500721070e06ed06cc06b906980677064805ef05ce05bb059a058705660537051604f504d404c104ae048d045e043d042a040903e803c703980377036403510322030f02ee02bf029e028b026a0249022801f901e601c501a401830162013300e800c700b2009d008800210000
  0xbbe000140004800054d140003800053b940003800052d140002aa8a872990a402800051f900004800050a1c000283ca00013fc50000a0003c000273ca0003c0002689e000133e50001e00012fe400009df26f89842580a00012bc70001c0003800024cc92270000e00009027000047f9c000247c8e728000e00008c27000045f9c00022b8a00011bc44b900003800043d1000021bca00038000213dc000107c5000085e209ca000145c4f5128e44290204000080d58000c0001e0000fbec00007ef1f0d80000f7c90001e0000f3e7000078e600003beb00001eb4767480003ae2c0007800039bbc0007800038fa80001cbc7034800037f300001bb580000db8b0001e0003c0001aec6a7480009000068f4800034f8ce2a000066e60000a000064f6800031f3400018b580000cba30c30000780002ffa800017b980000bbac00005cc480003060b72b00007fc1d286c9168960000b3660000a0002800015a4a0001c000151ca0001c00014a4a0000af22ab8a6828814000143c8000280001390e00009be500004ce2800050001e000093e50001e00008e4f000046f28000f000044f20000257891c22a08605000042e38000e0001c00008061f938000700001e9380000f3ce00007de1db94000700001c9380000e3ce00006fc500003ae0d9c80001c0000d248000067e50001c000063ee000030e2800019705ee500004fe12e44170d542e02000016eac0007800015bbc0007800014fa40000abc2835000013f3000009b5800004b8b000180003c00008bd8000047e109b0000083940003c00007bce00003bcc00001cd600000fe836ea00001ac58000f0001e00003160bba8000500000afa800005bc1414800009f300004800008fb40000439a00001fac000012d03a180003c000033d4000017cc00000ad6000004e24000037008a5800016604940cc80e4b000006b30017fc00c3e0063f0000abb1628059011c0350090c00000348

theorem cut50 (cfg : Conditions G) : Excluded G roots 51 :=
  advance (lo := 50) cfg (cut49 cfg) part50 (by decide +kernel)

def part51 := unpack 0x101d100a0ff70fd60f990f780f650f440f230f100eef0ece0ebb0e9a0e790e660e450e240df50daa0d890d760d630d420d2f0d0e0cfb0cda0cb90c6e0c4d0c2c0c0b0bf80be50bc40bb10b900b530b320b1f0afe0add0abc0aa90a880a670a460a0909f609d509b4099309720951092208e508c408b1089e088b084e082d081a080707e607d307b2079f077e075d071206f106de06cb06aa0697067606630642062105d605b50578056505440523050204d304b204910470045d044a0429041603f503b803970384036303420321030e02ed02cc02ab026e025b023a021901f801d701b60187016601530132011100f000cf00ae008d005e00210000
  0x1200024000280003da240001f547c41e8d20000f3e40001c0000efee000076e200004000074f4800039f240002800038c900001c3d2000380001bbdc0000dbc900006fe1b1120000f1c3ac8e4a358100001ab4e000100007800033f900004800032fa40007800031a2400018bca0000d1e3348c8a30810000183980000bfac00005ec380009000180000b7ec000180000b3ec00005cf1694583480002bf10000200002afb0000153980000a7a9000080000a3ec000050e6000027ea400015b45251380800028000132d4000097e400004ae4800024ea40001230800009b823b1c0001a705d61194e00008b6600008000240002800021c884a20810000103da00010000780001ef90000480001dfa4000780001ca240000e3ca00007de1e4874a1b8100000db9a000100007800019f900004800018fa40007800017a240000bbca000069e194860a168100000b39a00007fc1ae0576d00008000053e9000028e4800013e900000ab42653800012e28000092d4000047460001200030000083d80003000007bd8000043e0fa83a6900001ce20000400001af600000cf30000063520001000005bd800002bcc000014d480000de82ea098100005000008da8000043c800001fc900000ed4800006e1000004b00c73000005d9c0007000004fb80000238e00000fa4000006c4800002da400001288000015401b1c00011282270094c00000328

theorem cut51 (cfg : Conditions G) : Excluded G roots 52 :=
  advance (lo := 51) cfg (cut50 cfg) part51 (by decide +kernel)

def part52 := unpack 0x11ca11b711a4117511541141112e10ff10de10cb10b8108910681055104210130ff20fdf0fcc0fab0f980f770f640f430f220f0f0efc0ee90eac0e990e780e650e440e070dae0d9b0d880d590d460d250d120cf10cde0cbd0c720c5f0c4c0c2b0c180bf70bba0b8b0b780b650b360b230b020aef0ace0abb0a9a0a4f0a3c0a290a0809f509d409970968095509340921090008ed08cc08b90898084d083a081907f807e507c407b107900761074e072d071a06f906ca067f066c065906380625060405f105d005af059c0589057605390526050504f204d10494043b04280415040203d303b2039f038c035d034a032902fa02e702d402a5029202710242022f021c020901cc01b9019801850164012700ce00210000
  0x1800078000d00008942205e00010fe60001e0003800021508417800041f9800058000f00008142005e0000ffe6000180003c0001f507c1780003df9800038000f000078f38000f000076f38000f00007447800039f9c00068000f0001a0000e3c3838de6d0001e0000dbe60001e0000d7e600006ef1b386ad380003cf8efc3ae8e4c3481c00038000700006741985e000200001905e0001c000189d0000200001811e0000cbe31d0c302faa400038000f00005cf38000f00005af380002ef8b6c2c81c00017bc58a3000070000e0000ac82a8bc00048000298bc0003800028ba40004800027a3c000153c52a14244e54000070001e000097e70001e000093e700004cf12984803800026f88f460001e00008a8f000100000870900012000083280001e00007e2f000044a10a44080f94e0003c0000f11e000077e700010000073090001200006fe8000038f0da0e000240000d250000240000cbd0000067e18c9c0000f7c3aa0d643083000070001e00005be70001e000057e70001e0000522f000028f38000b0001e0002c00009b0257090d60003c00008bcc0003c000083cc000047e10e03f6700002ef0b302ab09d81e03800070001e0003c00006cc1a1780000cf9c00078000f000017f05a120003c000053cc00002be09d1c00078000f000011f042500003c00003bcc00001fe06d1c00058000f0001600001780530126b0001e00000fe70001e00000be7000008f01b004b300000e78314094819001a9c00022bc86e20b47ec1eac68a15e44680bdc1d50080c000003ca

theorem cut52 (cfg : Conditions G) : Excluded G roots 53 :=
  advance (lo := 52) cfg (cut51 cfg) part52 (by decide +kernel)

def part53 := unpack 0x6f606e306d006bd06aa0697068406470634061305ac05990578056505440531051e04fd04ea04c9048c0479046604450432041103d4037b035a03470334030502e402d102b0028f0260023f022c0219020601c901a80195017401530140011f00fe00eb00ca00a9005e003d0000
  0x2c00058000b000180003c00078000700003270c5830478000c00002e3600001b606b21a4066e17985a2b0001a000057ed0001c000053ee000100003c00009bd00001c000093d000004fe12c84608000120003c000083d20001c00007bd2000043e0fc03a0900002cf0ab828d08a41c8500000df1800070000f000019f0619c00002fed0001c00002bee000014e680000b70268d000012d300009000100002800004240f80394e00001bed0001c000017ee00000ae68000f000008f5000003f340007800002fa80000139a000019c04d00d201c3400000b4c000035a08b80206

theorem cut53 (cfg : Conditions G) : Excluded G roots 54 :=
  advance (lo := 53) cfg (cut52 cfg) part53 (by decide +kernel)

def part54 := unpack 0x15261513150014ed14cc148f146e145b143a1419140613e513c413b11390136f135c133b131a12eb12a0127f126c12591246122511e811c711b411931172115f113e111d110a10e910c810b51094107310440ff90fd80fc50fb20f9f0f8c0f790f660f530f160f030ee20e7b0e5a0e470e260e050df20ddf0dbe0d8f0d6e0d5b0d480d270d140cf30cb60ca30c820c610c320be70bc60bb30ba00b8d0b7a0b670b540b410b040af10ad00a690a480a350a1409f309e009cd09ac097d095c094909360915090208e108a408910870084f082007d507b4079f078c0779076607530740072d071a06dd06ca06a90642062f060e05fb05da05c705b405930580055f0522050f04fc04db04c804a7046a041103f003dd03ca039b037a03670346032502f602d502c202af029c025f023e022b020a01e901d601b5019401810160013f00f400d3009600210000
  0x1a7c00068000d000180001436d0000a3c28aca04680004ffac000700004efb8000273960002c00026bda000133cd0001800012fab000096f68000e000094f7000049f34000257892b680004f7137a4c61222b000090d50000d0001a0002c0002331a00011d846d9168d00008af60000e000088f7000043f300006000042fb40002139a0002c00020b58000103ed0001c0000ffee00007ee680004070fb8d000089e21b483b1f0580000f7aa000160003000058000b0001a00034000480003ac8e9039a3400060000389300001e707891ddc7661c887015800037fa00007000036fb80001b390000340007000034fb80001abc6826800033f2000068000e000064f70000f000062f6800032f8c7030934000700002ffb800017b920000c1c2eea00001bb86bd19a45c0400002dea800058000c000160002c00068000d000100000ab22a40a68d000180000a24c000059c162057715985221405600009fe90001c00009bee00004ce48000d0001c000093ee00004af1209a00008fc90001a00038000113dc0003c00010bda00008be21c8824d0001c00007fee00003ee4000020707ba900004ee12f44680f012000077aa0035f8000b000160002c00060000f0001e000180000d1c3360c91e000300000c0d800007181bc86d01ab0626178ac0006800016fb40007000015fb800040000f000028f400006000026f4000014f84f21282000048000f000022f480006000020f4800011f84300f8240000bbc2ce0ab424907a1400003bc70001c0003c00006fc1a7700000cfb4000700000bfb800005b9a000031c0aa340000534e0002400040000a000012904601053000007fb40007000006fb80000339a0003c00002bd4000013cd0001e00000fea000006e68000077017404480b0d000004d380000e6826c0181c00029348fc1eac5a90ea03970099400000385

theorem cut54 (cfg : Conditions G) : Excluded G roots 55 :=
  advance (lo := 54) cfg (cut53 cfg) part54 (by decide +kernel)

def part55 := unpack 0x10a1108e106d105a10391026101310000fed0fbe0f570f440f230f100eef0edc0ec90ea80e950e740e370e240e110df00ddd0dbc0d7f0d260d050cf20cdf0cbe0c9d0c8a0c690c560c350bea0bd70bb60b950b820b610b400b030ae20acf0abc0a9b0a880a670a460a330a1209c709b409930972095f093e091d08e008bf08ac0899087808650844080707e607c5077a075907460733070406e306d006bd068e066d064c0639061805f705ba05990586056505440523050204d304b2049f048c0479043c041b040803e703c603b303920371035e033d031c02d102b0029d027c025b023a021901f801e501c401a3018201610140012d010c00eb00ca00a9005e003d0000
  0x160002400020316000200001fb160003000058000c000180000f563c93000020707f91f607c51ec878158000b000076f58000c000074f6000080001e0000e3e80000e0000dfe8000072f1c246e04000090001e0000d7e90000e0000d3e900006cf1aa0680480003bf8eb839d8db233c1400019b9400034000780003183c00018bda0003c000183da0003c00017bd20000c9e30c8bf02ea34000380002dfac00016b960001c000163d80000afcc00005ce167056b280002aea800068000f000052f68000f00005007800027fb40007800026fa000014fc51913a04c468000700004af5800024f2c0003800023fb000011b98000097c24608b65000044d50000d0001c000083ee0001c00007fee000042f101c3e4680001ef140000f3540000cba2a488701dba80000eb0c00034000680001c606ecd000036f60000e0001c000068e199380000cbda000063cc0001800005fed00002ee680001af061a16b300000b3560003c0000abca000053cc000028d6000013e2c0000af02615800012d980003800070000e000047611484305000020f58000f00001ef280000ef2c000780000df9400006b9600038000063dc00002fcb00001fe07241980595600002baa00016000026ab000012f6800008f340000434e00001f8a0001600001aab00000cf6800005f3400002b4e0000138a0001e00000fe5000006e6000002eb0000013140000298074811001ba800000acc000073612380206

theorem cut55 (cfg : Conditions G) : Excluded G roots 56 :=
  advance (lo := 55) cfg (cut54 cfg) part55 (by decide +kernel)

def part56 := unpack 0x10a1108e106d105a10391026101310000fed0fbe0f570f440f230f100eef0edc0ec90ea80e950e740e370e240e110df00ddd0dbc0d7f0d260d050cf20cdf0cbe0c9d0c8a0c690c560c350bea0bd70bb60b950b820b610b400b030ae20acf0abc0a9b0a880a670a460a330a1209c709b409930972095f093e091d08e008bf08ac0899087808650844080707e607c5077a075907460733070406e306d006bd068e066d064c0639061805f705ba05990586056505440523050204d304b2049f048c0479043c041b040803e703c603b303920371035e033d031c02d102b0029d027c025b023a021901f801e501c401a3018201610140012d010c00eb00ca00a9005e003d0000
  0x160002400020316000200001fb160003000058000c000180000f563c93000020707f91f607c51ec878158000b000076f58000c000074f6000080001e0000e3e80000c0000dfe8000072f1c246e04000090001e0000d7e90000c0000d3e900006cf1aa0680480003bf8eb839d8db233c1400019b9400034000780003183c00018bda0003c000183da0003c00017bd20000c9e30c8bf02ea34000300002dfac00016b9600018000163d80000afcc00005ce167056b280002aea800068000f000052f68000f00005007800027fb40007800026fa000014fc51913a04c468000600004af5800024f2c0003000023fb000011b98000097c24608b65000044d50000d0001c000083ee0001c00007fee000042f10183e4680001ef140000f3540000cba2a488701db280000eb0e00034000680001c606eed000036f60000e0001c000068c199380000cbda000063cc0001800005fed00002ee680001af061a16bb00000b3560003c0000abca000053cc000028d6000013e2c0000af02615800012d9c0003000060000c000047611484305000020f58000f00001ef280000ef2c000780000df9400006b9600038000063dc00002fcb00001fe07241980595600002baa00016000026ab000012f6800008f340000434c00001f8a0001600001aab00000cf6800005f3400002b4c0000138a0001e00000fe5000006e6000002eb0000013140000298074811001b2800000ace000073612300207

theorem cut56 (cfg : Conditions G) : Excluded G roots 57 :=
  advance (lo := 56) cfg (cut55 cfg) part56 (by decide +kernel)

def part57 := unpack 0xcc30cb00c8f0c7c0c690c560c270c140bf30bc40bb10b9e0b6f0b5c0b3b0b0c0af90ad80a710a500a3d0a2a0a0909f609d509b40977095609430930090f08fc08db08c808b508940865081a07f907e607d307b20791077e076b074a071b06de06bd06aa06970668065506340621060005c305a2058f056e054d052c051904f804d704b60479046604530424041103f003dd03bc037f035e034b032a030902e802d502b40293027202350222020f01fc01bf019e018b017801570144012300e600c5009600210000
  0x68000b000062c68000d0001c0003c00017fc5ee58000b00005c3580002ed8b68d0001c0003c000167c58e58000b0000562580002bd8aa8d000160000a7ab000063c186c604168c5421481a0000a3ec0001c0003c00013bdc0002c0001301a000097ee00004ff13544a17000024f3000068000f000046f68000e000044f70000e0001e000083ee000042f1035c00008fe22f08781fa340000fb9600034000780001ddb80000ebda0002c000700001bfb80000e3c36d580001e787361a8340000d3980003800078000197863cb0001600005e6b0001600005b8b000030b0b902c06000015fb400068000148300000a3d600004fcb0001000004b28000024f5800011f2c0000ab82620881a000380007800010783fcb0001600003a4b000160000378b00001eb07101a0600000cfb4000680000b83000005bd600002bcb0000c000026e6000012f5800008f2c00006381430401a0003800078000f00000ef03700c57000005fac00068000e000008f70000e000006f7000004f80f802a3400001396000015c01e2c000143848d0f6c334084c0f200818000003aa

theorem cut57 (cfg : Conditions G) : Excluded G roots 58 :=
  advance (lo := 57) cfg (cut56 cfg) part57 (by decide +kernel)

def part58 := unpack 0xb160b030af00acf0a920a710a5e0a4b0a1c09fb09da09c709a60985096409510930090f08ee08a30882086f085c083b080c07eb07ca07a90796078307620733071206f106d006bd06aa067b065a064706340613060005df05a20581056e055b0548051904f804e504d204a304820445042403e703c603b303a003710350033d031c02fb02e802c702a60269024802270214020101ee01bf019e018b01780149012800eb00ca00a90088004b0000
  0x3400068000a0000545680002b60aaa299b400014bd8000380007000028209e2e00004ef6800026f3000050000259b000012bda000093cd0001400008eac000046f6800022f3400014784cd12144436000021eac000400009000040f4000020f87ea800003ee600001eeb00000f31600024000400001cfa40000ebc385480001bf300000db5800006b8b00012000200000ce43285000018f9c00070000f00002ef70000f00002cf7000017f85b215c380000ab8e00038000480008000027909a1400004bee000120002000008e42285000010fb80000a3c24d0831c00003fc7000030e0a581e0380000ee9800048000800001b906a14000033ec0001c00002fee000016e60000e000014f7000009f30000063815904a18000023a7000010c30000e000120002000003640c85000005fb800048000800000990221400000fee00000ef02b406c7000002f180000134e0000078700001cc03dc0203000021607721a40026b

theorem cut58 (cfg : Conditions G) : Excluded G roots 59 :=
  advance (lo := 58) cfg (cut57 cfg) part58 (by decide +kernel)

def part59 := unpack 0xb160b030af00acf0a920a710a5e0a4b0a1c09fb09da09c709a60985096409510930090f08ee08a30882086f085c083b080c07eb07ca07a90796078307620733071206f106d006bd06aa067b065a064706340613060005df05a20581056e055b0548051904f804e504d204a304820445042403e703c603b303a003710350033d031c02fb02e802c702a60269024802270214020101ee01bf019e018b01780149012800eb00ca00a90088004b0000
  0x3400068000a0000545680002b60aaa2993400014bd8000380007000028209e2e00004ef6800026f30000500002593000012bda000093cd0001400008eac000046f6800022f3400014784cd12144426000021eac000300007000040f3000020f87ea600003ee600001eeb00000f3160001c000300001cf9c0000ebc385380001bf300000db5800006b8b0000e000180000cdc3265000018fa400070000f00002ef70000f00002cf7000017f85ae15b380000ab920003800038000600002770999400004bee0000e0001800008dc2265000010fb80000a3c24d0831c00003fc9000030e0a601e0480000eea000038000600001b706994000033ec0001c00002fee000016e60000e000014f7000009f30000063815704998000023a9000010c40000e0000e00018000035c0c65000005fb800038000600000970219400000fee00000ef02b406c7000002f20000013520000078900001cc03e402040000216076e1a30024b

theorem cut59 (cfg : Conditions G) : Excluded G roots 60 :=
  advance (lo := 59) cfg (cut58 cfg) part59 (by decide +kernel)

def part60 := unpack 0x18a31890187d186a18571828181517ca17b7179617831762174f172e16f116de16cb16aa167b166816551634160515ba15991586156515521531150214e114c014ad148c146b144a140d13ec13d913c613b313a01371135e1313130012df12cc12ab12981277123a1227121411f311c411b1119e117d114e110310e210cf10ae109b107a104b102a10090ff60fd50fb40f930f560f350f220f0f0efc0ee90eba0ea70e5c0e490e280e150df40de10dc00d830d700d5d0d3c0d0d0cfa0ce70cc60c970c4c0c2b0c180bf70be40bc30b940b730b520b3f0b1e0afd0adc0a9f0a8c0a790a580a290a1609f509d409a5098409630950093d091c08ed08da08b9089808690848082707ea07d707c407b1079e076f075c071106fe06dd06ca06a90696067506380625061205f105c205af059c057b054c050104e004cd04ac0499047804490428040703f403d303b2039103540341032e030d02de02cb02aa0289025a02390218020501f201d101a2018f016e014d011e00fd00dc009f008a00750000
  0x39f80008000100001c000300005e3976c80001000017ce5eb174a5ca20000780005be3c000680005afb40007000059fb80002dbcb4e2cb56000200005800057fac0002c3cae540000b0001e000157eb0000acf2aa56000171e58d95a8548240002a398000200002985e00020000293d000014be5182400028b96000143ab0001000013feb00009ee580004eea000029f4a02270180001378a000120002400038000600009772599200024000265c986255494448000f000092c78000d000090f68000e00008ef7000048f91fc46eac00048000b00008af5800045f912a9000160003c00021bd600010fe42c2c00024fc8cb22108404000041f3000048000408bc000480003ffa4000203c7e0400003ef2c0001f356000240001ebd60000f3cb000078d480004168f643b8300001db1400018000300009000100000e5238c18000300003a48e703828de860001e0000db8f0001a0000d7ed0001c0000d3ee00006cf1ab868d580006000160000cbeb000066f1914c0002c0007800030fac00018bc607580003778cf631a0be0700005ee60000600005c178000600005af300002df8b207000058e580002beac000300002afac000153960000a7a600005dd158c52060000e0001000009fe6000050f1385c00020000133d0000097c600004de1280e000093ab000048c58000e0001200008be6000046f1105c0002400010bd2000083c6000043e1000e00007fab00003ec5800028e08f21ec2800038000700012000200000e6438838000700003b90ea03750d90e0003c0000d31e000340000cbda000380000c3dc000067e18f05fab0000e0002c0000b3d600005be15a9c00058000f000028f5800014f84ecb000035f0bac2a40980c00004bcc0000e0000462f0000e000043e7000022f0800c00003fcb00001ed58000700001cf580000df2c00006b4e000049a0e98320c0001c0002000005bce00002fe0a8b80004000009fa000004b8e000029c088180000435600001f8b0001c00024000033ce00001be058b80004800004fa40000238e000015c0381800001b5600000b8b000018c03a40485001d7c00efe00017f84d48eb01e3806c0118024a

theorem cut60 (cfg : Conditions G) : Excluded G roots 61 :=
  advance (lo := 60) cfg (cut59 cfg) part60 (by decide +kernel)

def part61 := unpack 0xb9a0b870b740b450b240b110afe0acf0aae0a9b0a880a670a3809ed09cc09b909a6098509720951093008f308d208b1089e088b085c0849082807f907d807b707a4079107700741072006ff06b406930680065f064c062b061805f705ba05a7058605650536051504f404d304c004ad048c046b04580445041603f503b803970384037103500321030002df02cc02b9028a02690248022701ea01d701b60195017401530124011100f000cf00ae008d006c003d0000
  0x3000078000f00005951605e0000afec0001e0003c000157854d7800029fb0000400009000050f4000028f89e8800005af15ac524138d800009bcb0001a0003c00012bda000380001205c00008fed00004bf12544616800022f30000113560003c00078000217083af0001000007fe8000040f0f8d600007bcc00003cd60000800012000073e800003af0e11000006fcc000036d6000026688781da06a6b000034c50000f0000322780006000030f30000700002ef3800018f85ee16b240007000015fb80000ab92000059c14a200000a35600004f8b000026b5000070001e0000470f000022f38000c0001800004080f9ac00007bce000049e10b03a0700001ce30000d0001e000033ed00001af0621a00002fc7000016d30000c000180000288099ac00004bcc000023c7000010d380000de82ae078180007000006fb800003390000017ab00000ac58000076013090001c00000fee000006e4800002eac0000131600000768000008b00a14000067612c0026a

theorem cut61 (cfg : Conditions G) : Excluded G roots 62 :=
  advance (lo := 61) cfg (cut60 cfg) part61 (by decide +kernel)

def part62 := unpack 0xb9a0b870b740b450b240b110afe0acf0aae0a9b0a880a670a3809ed09cc09b909a6098509720951093008f308d208b1089e088b085c0849082807f907d807b707a4079107700741072006ff06b406930680065f064c062b061805f705ba05a7058605650536051504f404d304c004ad048c046b04580445041603f503b803970384037103500321030002df02cc02b9028a02690248022701ea01d701b60195017401530124011100f000cf00ae008d006c003d0000
  0x3000078000f00005951605e0000afec0001e0003c000157854d7800029fb0000480008000050f4800028f89e8900005af15ac524138d800009bcb0001a0003c00012bda000380001205c00008fed00004bf12544616800022f30000113560003c00078000217083af0001200007fe9000040f0f8d600007bcc00003cd60000900010000073e900003af0e11200006fcc000036d6000026688781da06a6b000034c50000f0000322780006000030f30000700002ef3800018f85ee16b200007000015fb80000ab90000059c14a240000a35600004f8b000026b5000070001e0000472f000022f38000c0001800004080f9ac00007bce000049e10b03a0700001ce30000d0001e000033ed00001af0625a00002fc7000016d30000c000180000288099ac00004bcc000023c7000010d380000de82ae078180007000006fb800003392000017ab00000ac58000076013280001c00000fee000006e4800002eac0000131600000768000008b00a54000067612c8026a

theorem cut62 (cfg : Conditions G) : Excluded G roots 63 :=
  advance (lo := 62) cfg (cut61 cfg) part62 (by decide +kernel)

def part63 := unpack 0x17dd17c817b317a0178d177a174b172a1717170416d516b416a1168e166d163e15f315d215bf15ac158b15781557153614f914d814b714a414911462144f142e13ff13de13bd13aa1397137613471326130512ba12991286126512521231121e11fd11c011ad118c116b113c111b10fa10d910c610b310921071105e104b101c0ffb0fbe0f9d0f8a0f770f560f270f060ee50ed20ebf0e900e6f0e4e0e2d0df00ddd0dbc0d9b0d7a0d590d2a0d170cf60cd50cb40c930c720c430c060bf30be00bcd0b9e0b7d0b6a0b570b280b070af40ae10ac00a910a460a250a1209ff09de09cb09aa0989094c092b090a08f708e408b508a2088108520831081007fd07ea07c9079a07790758070d06ec06d906b806a50684067106500613060005df05be058f056e054d052c0519050604e504c404b1049e046f044e041103f003dd03ca03a9037a035903380325031202e302c202a1028002430230020f01ee01cd01ac017d016a01490128010700e600c5009600590000
  0xf3e007bf003ef8000c0001e0003c0002d54b417800059fb000078000f0000b1e2c35e00015fec0000c0001c0002b3cc00015be55a180002dbcb2b2b90aa26000054f2c00068000f0000a6f68000e0000a417000051fb400029fca552885a000143cc0000a0d58000f0001e00013dc4eebc000300004df98000273c9a2580004cf300002635800018000380004af9800025bc9443000049f3000024b58000151a4fe12e84892c000243140003c000238de00020000233d00002400022bd200011be45c913070001c00010fee000086e3800044710a86000084d5800041e2c00020ad400024000780003fb3c0001fbd200030000600003e20f64b00007af480004078fb03c8240001e39000034000780003afb40001dbc7466800039f240001cb5000030000600003820de4b00006ef4000036f240001b3520000efa38c8d6080001c0000d3ee000068e3000033eac00019b160000d5832b1c0007000031fb800018b8e0000c3ab000060c580002fd98000192c5e65000047d902c2e92800060000f0001e0000b4a2c8bc000163d80003c000780002b70abaf000054f6000070000c0000a3e7000052f1410e0000b7e2bd8a682793000013b96000340007800025fb400070000248b8000123da000099e25288e2d000046e6000022eac00078000f000043e10b5e0001c000103ce000083e1f92c0000fb9800007bac0000e000180000ebce000077e1ca1c0000e39800006fac00004dd11303c40d89600006b8a0001e0000666f00010000063e80001200005fe9000032f0c242e830000e00002cf7000015f180000b782a43800014eac0000a31600004f6a000120003c000091de000047e900018000300000850202580000ffa4000097c2280781200003bc80001a0003c00006bda000037e0cbb40000639200002fa8000180003000005501425800009fa000004b92000023a900001cd05a410040000e00000ef7000006f1c000033560000178b00000fc029cc00038000023dc00000fc7000006d5800002e2c000012cc000013601ba80000d2c2670089400017365c496f02e3802c5

theorem cut63 (cfg : Conditions G) : Excluded G roots 64 :=
  advance (lo := 63) cfg (cut62 cfg) part63 (by decide +kernel)

def part64 := unpack 0x103e102b10180fe90fc80fb50fa20f730f520f3f0f2c0f0b0edc0e910e700e5d0e4a0e290e160df50dd40d970d760d550d420d2f0d000ced0ccc0c9d0c7c0c5b0c480c350c140be50bc40ba30b580b370b240b030af00acf0abc0a9b0a5e0a4b0a2a0a0909da09b909980977096409510930090f08fc08e908ba0899085c083b0828081507f407c507a407830770075d072e070d06ec06cb068e067b065a0639061805f705c805b50594057305520531051004e104a40491047e044f042e041b03fa03d903c603b30392037f035e0321030002c302a2028f027c024d022c020b01ea01c901b601a30182016f014e011100f000cf00ae00710050002f0000
  0x3000078000f00007d41f05e0000f7ec0001e0003c0001e7878d780003bfb0000400009000074f400003af8e6a800007ef1eac7651c8d80000e3cb0001a0003c0001bbda000380001b05c0000d7ed00006ff1b506a16800034f300001a3560003c000780003370cbaf000100000c7e8000064f188d60000c3cc000060d600008000120000bbe800005ef171500000b7cc00005ad600003868cf82fa8b26b000058c50000f0000562780006000054f300007000052f380002af8a6e28b240007000027fb800013b920000a1c26aa0000133560000978b00004ab5000070001e00008f0f000046f38000c00018000088a219ac00010bce000091e22b08207000040e30000d0001e00007bed00003ef0f21a000077c700003ad30000c00018000070a1b9ac0000dbcc00006bc7000034d380001fe872e198180007000018fb80000c39000005fab00002ec5800019605b090001c000057ee00002ae4800014eac0000a31600004f6800002cb09a140000af624c04a6a000160002c00008d42235000010f9c000700000ffb800007b8e00028000580000dfac000580000cfac000073c1a5060d400002fc7000020e0758160380000ae9800058000b0000135048d4000023e7000010e6000007eb000003b0c000280005800005fac0005800004fac000033c0a5020d400000fc6000006d3800002e1c00005300d70100c00000769000002a4000012500305

theorem cut64 (cfg : Conditions G) : Excluded G roots 65 :=
  advance (lo := 64) cfg (cut63 cfg) part64 (by decide +kernel)

def part65 := unpack 0x103e102b10180fe90fc80fb50fa20f730f520f3f0f2c0f0b0edc0e910e700e5d0e4a0e290e160df50dd40d970d760d550d420d2f0d000ced0ccc0c9d0c7c0c5b0c480c350c140be50bc40ba30b580b370b240b030af00acf0abc0a9b0a5e0a4b0a2a0a0909da09b909980977096409510930090f08fc08e908ba0899085c083b0828081507f407c507a407830770075d072e070d06ec06cb068e067b065a0639061805f705c805b50594057305520531051004e104a40491047e044f042e041b03fa03d903c603b30392037f035e0321030002c302a2028f027c024d022c020b01ea01c901b601a30182016f014e011100f000cf00ae00710050002f0000
  0x3000078000f00007d41f05e0000f7ec0001e0003c0001e7878d780003bfb0000480008000074f480003af8e6a900007ef1eac7651c8d80000e3cb0001a0003c0001bbda000380001b05c0000d7ed00006ff1b506a16800034f300001a3560003c000780003370cbaf000120000c7e9000064f188d60000c3cc000060d600009000100000bbe900005ef171520000b7cc00005ad600003868cf82fa8b26b000058c50000f0000562780006000054f300007000052f380002af8a6e28b200007000027fb800013b900000a1c26aa4000133560000978b00004ab5000070001e00008f2f000046f38000c00018000088a219ac00010bce000091e22b08207000040e30000d0001e00007bed00003ef0f25a000077c700003ad30000c00018000070a1b9ac0000dbcc00006bc7000034d380001fe872e198180007000018fb80000c39200005fab00002ec5800019605b280001c000057ee00002ae4800014eac0000a31600004f6800002cb09a540000af624c84a6a000160002c00008d02235000010f9c000700000ffb800007b8e00028000580000dfac000580000cfac000073c1a4060d400002fc7000020e0758160380000ae9800058000b0000134048d4000023e7000010e6000007eb000003b0c000280005800005fac0005800004fac000033c0a4020d400000fc6000006d3800002e1c00005300d70100c00000769000002a4000012500325

theorem cut65 (cfg : Conditions G) : Excluded G roots 66 :=
  advance (lo := 65) cfg (cut64 cfg) part65 (by decide +kernel)

def part66 := unpack 0x103e102b10180fe90fc80fb50fa20f730f520f3f0f2c0f0b0edc0e910e700e5d0e4a0e290e160df50dd40d970d760d550d420d2f0d000ced0ccc0c9d0c7c0c5b0c480c350c140be50bc40ba30b580b370b240b030af00acf0abc0a9b0a5e0a4b0a2a0a0909da09b909980977096409510930090f08fc08e908ba0899085c083b0828081507f407c507a407830770075d072e070d06ec06cb068e067b065a0639061805f705c805b50594057305520531051004e104a40491047e044f042e041b03fa03d903c603b30392037f035e0321030002c302a2028f027c024d022c020b01ea01c901b601a30182016f014e011100f000cf00ae00710050002f0000
  0x3000078000f00007d41f05e0000f7ec0001e0003c0001e7878d780003bfb0000300007000074f300003af8e6a600007ef1eac7651c8980000e3cb0001a0003c0001bbda000380001b05c0000d7ed00006ff1b506a16800034f300001a3560003c000780003370cbaf0000c0000c7e6000064f188960000c3cc000060d6000060000e0000bbe600005ef1714c0000b7cc00005ad600003868cf82fa8b24b000058c50000f0000563780008000054f400009000052f480002af8a7228c1c0007000027fb800013b8e0000a1c26a98000133560000978b00004ab5000090001e00008ecf000046f48000c00018000088a2192c00010bd2000091e22c08209000040e40000d0001e00007bed00003ef0f19a000077c900003ad40000c00018000070a1b92c0000dbd000006bc9000034d480001fe8732198200007000018fb80000c38c00005fab00002ec5800019605ac70001c000057ee00002ae3800014eac0000a31600004f6600002cb099940000af624b04a4a000160002c00008d42225000010fa4000700000ffb800007b9200028000580000dfac000580000cfac000073c1a50609400002fc9000020e0760160480000aea000058000b000013504894000023e9000010e6000007eb000003b10000280005800005fac0005800004fac000033c0a50209400000fc8000006d4800002e2400005300d90101000000767000002a30000125002c5

theorem cut66 (cfg : Conditions G) : Excluded G roots 67 :=
  advance (lo := 66) cfg (cut65 cfg) part66 (by decide +kernel)

def part67 := unpack 0x135613431330130f12fc12db12ac12991278126512441215120211ef11dc11c9117e116b114a1137111610e710d410c110ae109b107a1067100e0ffb0fda0fc70fa60f930f800f510f140e910e7e0e6b0e4a0e290e160df50de20dcf0dbc0d7f0d6c0d4b0d1c0cd10cbe0cab0c8a0c690c560c350c220c0f0bfc0bbf0bac0b8b0b5c0b110afe0aeb0aca0aa90a7a0a670a540a330a0409f109de09bd098e097b096809470934091308d6088b087808650852083f081e080b07ea0791077e075d074a07290716070306e206cf06ae0671065e064b062a05fb05a2058f057c0569055605350522050104a80495047404610440042d041a03f903e603c50388037503620341031202b902a6029302720251023e022b01fc01e901d601b50186015701440131010200e1009600210000
  0x28000500008000094270000800009226800049f123aa0001200011e4e0001200011a4d00008ee233540003400068000d0001c000115c44d110a4393400040000428240004800041820000212482850000d0001c00034000700003eab8000700004070ff43f28f883d934000680003c938000700003b93400078000f00007541d09e0000f1c3b68e6ea000096e257490922e086720587a31c8540002c0007800037d3c0001bbd6000300001b3d60002000048000a00006a91a6068260000f000066f6000033f8caeb000070f1b706b719056000300007800030d3c000183d80002c00017bd80002000048000a00005c916e05a258000f000058f580002cf8aeec000062f17ec5d7158580003c0004000029ca0000148de0000a862883c00078000800004ef4000027f89a090001e0002400012bd2000097e2482000058000f000046f58000c000044f6000023f88b8218ac000143c4c912204235000080001000020000780001eabc000780001dabc00010383fd0fa83c90e8100002c0000e3d6000300000dbd8000280004000019fa80004000018fa80000d3c32e0c354000280004000016fa00000bbc2c1500001cf86f81ad85f015a24000480009000120003c0000995e0003c0000915e000053c14684f412c0460900016000043eb0001800003fec0001400024000073d40002400006bd400003be0df033aa000140002400005bd200002fe0a8a800008bc20c07ac1890511000028000780000883c000043d4000340007000007701aad000100003c00002bd0000017e04ca0000033c08650000d0001c00000dc028b4000013d4000025e07b00e6018a80001c7c63c156c41a0aa4138009cc000003c7

theorem cut67 (cfg : Conditions G) : Excluded G roots 68 :=
  advance (lo := 67) cfg (cut66 cfg) part67 (by decide +kernel)

def part68 := unpack 0xa920a7f0a5e0a4b0a2a0a1709f609e309d009af099c097b093e092b091808e908d608b50886081f080c07f907ca07a90796077507540725071206ff06d006af069c067b065a062b0618060505d605b505a205810560053104e604d304c004910470045d043c041b040803e703c60389037603550334031302f202c302b0029d027c026902560227020601c901a80195017401530132011f010c00dd00bc009b007a003d0000
  0x280007800028fa80004800027fa80004000026fa800068000f00004af68000f000048f6800025f893823db400078000f000045c112da0003400010bda000087e20f2800014bc50e13a44c8119840150000a0001400007d21ec280000f3d6000380000ebdc000073cb00003be0e35600028000500001b486b0a000034f60000e000032f7000018f300000cf830d6000080001200005d2168200000b3da000340000abd4000053ca00002be0a11a00007fc1be05f613b1c000400009000025909214000047ed0001c000043ee000020e68000e00001ef700000ef3400008b81f90721a0002c00006b16000033ed000018e680000bea800006f41663800090001e000027e9000140002800004581015000007fa4000053c1280381200001bc800012000017ed00000ae6800004ea000050000a00000760185400000be8000004e4800001ea400003340890081000004da0ad002e6

theorem cut68 (cfg : Conditions G) : Excluded G roots 69 :=
  advance (lo := 68) cfg (cut67 cfg) part68 (by decide +kernel)

def part69 := unpack 0x13bb13a81395138213451324131112f012cf12bc129b127a123d121c120911f611e311a61185117211511130111d10fc10db109e107d106a10571036101510020fe10fce0fbb0fa80f6b0f580f370f080ebd0eaa0e890e680e550e340e130e000ded0dcc0db90d980d5b0d3a0cef0cce0cbb0ca80c870c660c530c160bf50be20bc10ba00b8d0b7a0b590b460b250ae80ad50ab40a930a720a430a0609f309e009bf0990096f095c093b091a08f908ca08b708a4088308540833082007ff07de07bd078e0751073c07290716070306f006cf06ae069b06420621060e05ed05cc05b905a6058505640551053e050f04ee04b10490047d046a044904280415040203d303b2037503540341032e02ff02ec02cb029c028902680247021801bf01ac0199017801650144010700e600c5009600210000
  0x43f8000d0000c0003400026289742585a00012beb00016000127ed000092e68000b000090f6800047f3400025389162389600011ba70001a000180006800045d1148448b4000223d80003000021bda00010bcd00018000107ed000082e6800043f108c409300002034e00038000780003eebc0001f3dc000280001ebdc0002000048000d00007891de076150000f000074f500003af8e6ae00007ef1ee87951c89c000280001c3d60000dfcb000140000dbec00006ce60000d0001c0000d3ee0001c0000cfee00006af1a106626800032f280001c786ec1aec6403800031e980005000080000609400002fb280005000030b0bc62e8a8000173da0003800016bdc0000b3cd000140003800015bdc00038000153dc0000afe2ab0a62a000160000a38b000050f5000027f2800014b84e5680002df0b0a268b400078000b00004af5800025f8922c000048e50000f000046f5000022f2c0001135600008fa219a800078000c000040f6000020f87e2b00003ee50000f00003cf500001df300000eb5800007ba1c9a8000133442c0e2ce0089f000140001800050000800003294000018d18000500001ae868e19b0606178a80000bbda000380000b3dc000057cd000140003c0000a01e00004fea0001600030000097024b3000011fa80000a7c26608854000043cd000140003c0000781e00003bea000160003000006f01ab300000cfa800007fc1c60605400002fcd0001400028000055c14470000e000012f7000009f823460001c00001fee00000ee3000008701b4d00002de0aa820905a00c468000d0001c000013ee0001c00000fee00000af02100626800002f280000134c000017a01d1c00026748cc1fec62a0dd83650080e00000385

theorem cut69 (cfg : Conditions G) : Excluded G roots 70 :=
  advance (lo := 69) cfg (cut68 cfg) part69 (by decide +kernel)

def part70 := unpack 0xf570f440f310f1e0efd0eea0ec90e700e4f0e3c0e1b0dfa0de70dc60da50d920d710d500d3d0d2a0cfb0cda0cc70ca60c850c560c430c220c010bee0bcd0bac0b7d0b160b030af00acf0abc0a9b0a5e0a3d0a2a0a0909e809c709b40993097209510914090108ee08cd08ba0899085c083b0828080707e607c50796075907460733071206ff06de06a10680066d064c062b060a05f705d605b50594055705440523050204e104c00491047e046b043c041b040803e703c603b303a0037f036c034b030e02ed02b0028f027c0269023a021901f801d701b601a30190016f015c013b00fe00dd00bc009b005e00210000
  0x58000b00016000340001d29a000340001ca9a0000ef83b48eb039b8e22b000070f50000e00006ef7000036f280007800035fa40001ab940003c0001a3d00000cfca0001a0003400019646486800031fb00007000030fb8000183980000c5c2fdb0000680002eea8000173d80003800016bdc0000b3cc00005be162d80000dfc3668d323340bcc2b8a8000600009000054f600008000052f600002af8a7228c30000143940002400013bda00009bcd00004cd50000800004af6800024f340001235400009fa25c88f0a000100003c000113d00002400010bd200008be21c88208000040e60000a00003ef580001ef2c0000f35400007fa1da3000015b446b0e98e00030000480001bfb0000400001afb00000e3c3690d218000067cb00012000063ed000030e6800017eac0004000016fb40000b39a000057ab000032d0ba42a858000e000028f7000013f2800009b5600004b8b000029c0918e0002c000580001130422a000020f48000e00001ef700000ef2400050000b00001af58000b000018f580000df832c0b8a800005b9200003fc0e402a09000014d40000b00016000024c088a8000043d200001fcc00000ed6000006e2000050000b00000af58000b000008f5800005f812c038a800001b9000000ba9000004c4800009e0192018200000e7023a009cc00000365

theorem cut70 (cfg : Conditions G) : Excluded G roots 71 :=
  advance (lo := 70) cfg (cut69 cfg) part70 (by decide +kernel)

def part71 := unpack 0x179917841771175e173d172a171716f616ab168a1677166416351622160115d215b1159e158b156a15491536152314f414d3149614751462144f142e13ff13de13cb13aa13891368130f12ee12db12c812a7129412731236121511f411d311c011ad118c116b11581145111610f510b81097108410711050102110000fdf0fcc0fb90f8a0f690f480f270eea0ed70eb60e950e740e530e240de70dd40dc10da00d8d0d6c0d2f0d1c0cfb0cda0cb90c8a0c690c560c350c140bf30bd20ba30b820b530b400b2d0b1a0af90ae60ad30ac00a910a7e0a5d09f609d509c209af098e097b095a09390926090508ba0899088608730852083f081e07fd07ea07c9077e075d074a07370716070306e206a5068406390618060505f205df05a205810560053f051e050b04f804d704a80487047404530432041103e203c103ae039b037a036703460333031202c702a60293027202510230021d01fc01db01ba017d016a01490128010700e600b7006c004b0000
  0x117e008df0001a000280002d31a000340005000058a9c0002d70b3a2c94b026800057fb000070000e0000ad42b05c0003c0002abd4000157e54d340002a3980001c00078000528bc000293ce0002000048000514943060000a0f38000537946c4f81c00027b9400034000780004dfb4000273c9aa680004cf30000500004ba9c00025bda00012bcd0000aee29f49da26149426000049eac00068000e000090f68000e00008ef7000048f91fc46db400023398000117ac00008ac5800090001e00010eef000086f48000c00018000108e41b2800020bd2000111e42c10209000080e40000d0001e0000fbed00007ef1f1da0000f7c900007ad40000c000180000f0e3bb280001dbd00000ebc9000074d480003fe8f32398200007000038fb80001c38c0000dfaa00006ec500003960daeb000092c225c6c25800080001e0000d3e8000120000cfe900006af1a2466040000c000064d6000031fac00018b960000cbc30d18000183540003800017bdc0000bbca00005cd580002de2c00017f05a6500002cd9c0001aec58728000a0001400030000153580002800070000f000051f1415c00018000139d40000ad22ac0a6e29309e6268a8000133d6000280007800024fa8000780002383c00011bd40003c000113cc000095e24388ac218a800010b9600028000780001ffa8000780001e83c0000f3d40003c0000ebcc000081e1f3876c1c8a80000e39600028000700001afb80007000019fb80000dbc3460c854000063cb00004be10643780c19600005fa7000160002c0005800016f859215c2c0000abcc000053cc000028d6000013e1c00060000f000024f6000012f8462c000022e50000a000020f600000ff3000007b56000043a0e9a80000730e0002c000300000cfac000300000bfac000780000afac00006bc18905a01465800009f280007800008f980000439800001fac0001e00001be600000ce5800005eac00004b40e7028d40003c000023d400000fcc000006d6000002e18000027004a3800017604d40db00607000002b280005bd96ce2ba00205

theorem cut71 (cfg : Conditions G) : Excluded G roots 72 :=
  advance (lo := 71) cfg (cut70 cfg) part71 (by decide +kernel)

def part72 := unpack 0x1314130112ee12db12ba12a71286122d120c11f911d811b711a411831162114f112e110d10fa10e710b81097108410631042101310000fdf0fbe0fab0f8a0f690f3a0ed30ec00ead0e8c0e790e580e1b0dfa0de70dc60da50d840d710d500d2f0d0e0cd10cbe0cab0c8a0c770c560c190bf80be50bc40ba30b820b530b160b030af00ac10aa00a8d0a6c0a4b0a380a1709f609b909980985096409430922090108ee08cd08ac088b086a082d081a080707e607d307b2077507540741072006ff06de06cb06aa06890668062b061805f705d605b5059405650528050704f404e104c004ad048c044f042e041b03fa03d903b803a5038403630342030502e402c302a2028f027c025b0248022701ea01c901b60195017401530140011f00fe00dd00a0007f005e003d0000
  0x800010000200006800048bb40006800047bb4000253093b24a89092381000011be70001c000117ee00008ae38000f000088f5800043f1c0007800042fa80002138e00034000680004159034d000080f60000e00007ef700003ef300001ff87c860000d00007ad380003cfb0000700003bfb80001db980000f1c3ac30000233889d21ac83a1ed874038000c000100000e3ec000100000dfec000072f1c2c6ea6000036f1c0004000035fb40001ab9a0000d3a7000100000cfed000066e6800032e9c0001b3468b1928e0001c0004000030fa0000400002ffa000018bc6061780e0000bbcc0000e0000b7e800005ae400002ce9c00017345826000039e8c702bb2400050000b000055b150540000a7e80001c0000a3ee000050e40000e00004ef7000026f2000014b84f913010000097a70001c000093ee000048e3800023ea000011b1000038000113dc000087c7000042d4000020e2000012b04561000e00030000380001efb0000380001dfb00000fbc3cb0ea98000073c80000e00006fed000036e680001aea00003800019fb40000cb9a000063a8000038d0d2c30a40000e00002ef7000016f1c0000b3500000578800002fc0a9920000ad81fc852e6000028b2800080001e00004be80000c000047e8000026f09242204000010f1c000780000ff9c00007b9000003ba80001e000037e600001ae400000cea000008341c60600e00002f8a000016b500000ad1400040000f000012f400006000010f4000009f82320782000003b8e0003c000033ce000017c800000ad40000f000008f3000003f2000001b5000001ba04b00a07000004c5000001da800000a8a00004f40a200205

theorem cut72 (cfg : Conditions G) : Excluded G roots 73 :=
  advance (lo := 72) cfg (cut71 cfg) part72 (by decide +kernel)

def part73 := unpack 0x135613431330130f12fc12db12ac12991278126512441215120211e111ce11ad117e116b11581145113210e710d410c110ae109b107a1067100e0ffb0fda0fc70fa60f930f800f510f140e910e7e0e6b0e4a0e290e160df50de20dcf0dbc0d7f0d6c0d4b0d1c0cd10cbe0cab0c8a0c690c560c350c220c0f0bfc0bbf0bac0b8b0b5c0b110afe0aeb0aca0aa90a7a0a670a540a330a0409f109de09bd098e097b096809470934091308d6088b087808650852083f081e080b07ea0791077e075d074a07290716070306e206cf06ae0671065e064b062a05fb05a2058f057c0569055605350522050104a80495047404610440042d041a03f903e603c50388037503620341031202b902a6029302720251023e022b01fc01e901d601b50186015701440131010200e1009600210000
  0x28000500008000094270000800009226800049f123aa0001200011e4e0001200011a4d00008ee2335400020000228120002400022010000113243c2800068000d0001a00038000217884a20d482268000d0001c00034000700003eab8000700004070ff43f28f883d934000680003c938000700003b93400078000f00007541d09e0000f1c3b68e6ca000096e257490922e086720587a31c8540002c0007800037d3c0001bbd6000300001b3d60002000048000a00006a91a6068260000f000066f6000033f8cacb000070f1b706b619056000300007800030d3c000183d80002c00017bd80002000048000a00005c916e05a258000f000058f580002cf8aecc000062f17ec5d6158580003c0004000029ca0000148de0000a862883c00078000800004ef4000027f89a090001e0002400012bd2000097e2482000058000f000046f58000c000044f6000023f88b8218ac000143c4c912204235000080001000020000780001eabc000780001dabc00010383fd0fa83c90e8100002c0000e3d6000300000dbd8000280004000019fa80004000018fa80000d3c32e0c354000280004000016fa00000bbc2c1500001cf86f81ad85f015a24000480009000120003c0000995e0003c0000915e000053c14684f412c0460900016000043eb0001800003fec0001400024000073d40002400006bd400003be0df033aa000140002400005bd200002fe0a8a800008bc20c07ac1890511000028000780000883c000043d4000340007000007701aad000100003c00002bd0000017e04ca0000033c08750000d0001c00000dc028b4000013d4000025e07b80e6018a80001c7c63c156c41a0aa41380098e000003c6

theorem cut73 (cfg : Conditions G) : Excluded G roots 74 :=
  advance (lo := 73) cfg (cut72 cfg) part73 (by decide +kernel)

def part74 := unpack 0xa920a7f0a5e0a4b0a2a0a1709f609e309d009af099c097b093e092b091808e908d608b50886081f080c07f907ca07a90796077507540725071206ff06d006af069c067b065a062b0618060505d605b505a205810560053104e604d304c004910470045d043c041b040803e703c60389037603550334031302f202c302b0029d027c026902560227020601c901a80195017401530132011f010c00dd00bc009b007a003d0000
  0x280007800028fa80004800027fa80004000026fa800068000f00004af68000f000048f6800025f893823db400078000f000045c112da0003400010bda000087e20f2800014bc50e13a44c8119c40150000a0001400007d21ec280000f3d6000380000ebdc000073cb00003be0e35600028000500001b486b0a000034f60000e000032f7000018f300000cf830d6000080001200005d2168200000b3da000340000abd4000053ca00002be0a11a00007fc1be05f613b98000400009000025909214000047ed0001c000043ee000020e68000e00001ef700000ef3400008b81f90721a0002c00006b16000033ed000018e680000bea800006f41673000090001e000027e90001400028000045c1015000007fa4000053c1280381200001bc800012000017ed00000ae6800004ea000050000a00000770185400000be8000004e4800001ea400003340890081000004da0ad002c7

theorem cut74 (cfg : Conditions G) : Excluded G roots 75 :=
  advance (lo := 74) cfg (cut73 cfg) part74 (by decide +kernel)

def part75 := unpack 0x13bb13a81395138213451324131112f012cf12bc129b127a123d121c120911f611e311a61185117211511130111d10fc10db109e107d106a10571036101510020fe10fce0fbb0fa80f6b0f580f370f080ebd0eaa0e890e680e550e340e130e000ded0dcc0db90d980d5b0d3a0cef0cce0cbb0ca80c870c660c530c160bf50be20bc10ba00b8d0b7a0b590b460b250ae80ad50ab40a930a720a430a0609f309e009bf0990096f095c093b091a08f908ca08b708a4088308540833082007ff07de07bd078e0751073c07290716070306f006cf06ae069b06420621060e05ed05cc05b905a6058505640551053e050f04ee04b10490047d046a044904280415040203d303b2037503540341032e02ff02ec02cb029c028902680247021801bf01ac0199017801650144010700e600c5009600210000
  0x49f8000d0000e0003400026289742585a00012beb00016000127ed000092e68000b000090f6800047f3400025389172389600011ba60001a0001c0006800045d1148448b4000223d80003000021bda00010bcd00018000107ed000082e6800043f108e409300002034c00038000780003eebc0001f3dc000280001ebdc0002000048000d00007891de076150000f000074f500003af8e6ae00007ef1ee87951c89c000280001c3d60000dfcb000140000dbec00006ce60000d0001c0000d3ee0001c0000cfee00006af1a106626800032f280001c786ec1aec6403000031e9c0005000080000609400002fba80005000030b8bc62e8a8000173da0003800016bdc0000b3cd000140003800015bdc00038000153dc0000afe2ab8a62a000160000a38b000050f5000027f2800014b84e5680002df0b0a268b400078000b00004af5800025f8922c000048e50000f000046f5000022f2c0001135600008fa219a800078000c000040f6000020f87e2b00003ee50000f00003cf500001df300000eb5800007ba1c9a8000133442c0e2cc0095f000140002800038000800003294000018d1c000500001ae868e19b0606178a80000bbda000380000b3dc000057cd000140003c0000a01e00004fea0001600030000097024b3800011fa80000a7c26708854000043cd000140003c0000781e00003bea000160003000006f01ab380000cfa800007fc1c70605400002fcd0001400028000055814470000e000012f7000009f823470001c00001fee00000ee3800008701b4d00002de0aa820905a00c468000d0001c000013ee0001c00000fee00000af02100626800002f280000134e000017a01d1800026748cc1fec62a0ddc3650080c00000385

theorem cut75 (cfg : Conditions G) : Excluded G roots 76 :=
  advance (lo := 75) cfg (cut74 cfg) part75 (by decide +kernel)

def part76 := unpack 0xf570f440f310f1e0efd0eea0ec90e700e4f0e3c0e1b0dfa0de70dc60da50d920d710d500d3d0d2a0cfb0cda0cc70ca60c850c560c430c220c010bee0bcd0bac0b7d0b160b030af00acf0abc0a9b0a5e0a3d0a2a0a0909e809c709b40993097209510914090108ee08cd08ba0899085c083b0828080707e607c50796075907460733071206ff06de06a10680066d064c062b060a05f705d605b50594055705440523050204e104c00491047e046b043c041b040803e703c603b303a0037f036c034b030e02ed02b0028f027c0269023a021901f801d701b601a30190016f015c013b00fe00dd00bc009b005e00210000
  0x58000b00016000300001d298000300001ca980000efa3b48eb039b0e22b000070f50000e00006ef7000036f280007800035fa40001ab940003c0001a3d00000cfca000180003000019646486000031fb40007000030fb80001839a0000c5c2fdb4000600002ee28000173da0003800016bdc0000b3cd00005be162da0000dfc3660d323340bce2b8a8000600009000054f600008000052f600002af8a7228c30000143960002400013bda00009bcd00004cd58000800004af6800024f340001235600009fa25c88f0b000100003c000113d00002400010bd200008be21c88208000040e60000a00003ef580001ef2c0000f35400007fa1dab000015b446a0e98e00030000480001bfb0000400001afb00000e3c3690d218000067ca00012000063ed000030e6800017ea80004000016fb40000b39a000057aa000032d0ba42a850000e000028f7000013f2c00009b5400004b8a000029c0918e0002c000580001138422a000020f48000e00001ef700000ef2400050000b00001af58000b000018f580000df832e0b8a800005b9200003fc0e402a09000014d40000b00016000024e088a8000043d200001fcc00000ed6000006e2000050000b00000af58000b000008f5800005f812e038a800001b9000000ba9000004c4800009e0192018200000e7023b009cc00000365

theorem cut76 (cfg : Conditions G) : Excluded G roots 77 :=
  advance (lo := 76) cfg (cut75 cfg) part76 (by decide +kernel)

def part77 := unpack 0x179917841771175e173d172a171716f616ab168a1677166416351622160115d215b1159e158b156a15491536152314f414d3149614751462144f142e13ff13de13cb13aa13891368130f12ee12db12c812a7129412731236121511f411d311c011ad118c116b11581145111610f510b81097108410711050102110000fdf0fcc0fb90f8a0f690f480f270eea0ed70eb60e950e740e530e240de70dd40dc10da00d8d0d6c0d2f0d1c0cfb0cda0cb90c8a0c690c560c350c140bf30bd20ba30b820b530b400b2d0b1a0b070ae60ad30ac00a910a7e0a5d09f609d509c209af098e096d095a09390926090508ba08990886087308520831081e07fd07ea07c9077e075d074a07370716070306e206a5068406390618060505f205df05a205810560053f051e050b04f804d704a80487047404530432041103e203c103ae039b037a036703460333031202c702a60293027202510230021d01fc01db01ba017d016a01490128010700e600b7006c004b0000
  0x12fe0099f0001a000280002d31a000340005000058a980002d70b3a2c94b026800057fb000070000e0000ad42b05c0003c0002abd4000157e54d340002a3980001800078000528bc000293cc0002000048000514943070000a0f30000537946e4f81800027b9400034000780004dfb4000273c9aa680004cf30000500004ba9800025bda00012bcd0000aee29f49da26149426000049eac00068000e000090f68000e00008ef7000048f91fc46db400023398000117ac00008ac5800090001e00010ecf000086f48000c00018000108e41b2800020bd2000111e42c10209000080e40000d0001e0000fbed00007ef1f19a0000f7c900007ad40000c000180000f0e3bb280001dbd00000ebc9000074d480003fe8f32398200007000038fb80001c38c0000dfaa00006ec500003960dacb000092c22586c25800080001e0000d3e8000120000cfe900006af1a2466040000c000064d6000031fac00018b960000cbc30d1c000183540003800017bdc0000bbca00005cd580002de2c00017f05a7500002cd980001aec58628000a00014000280006000029eb000070000f000051f1415c0001c000139940000ad22ac0a8e29309e6268a8000133d600028000780002483c000123d40003c00011bd40003c000113ce000095e23b88ac218a800010b9600028000780001f83c0000fbd40003c0000f3d40003c0000ebce000081e1eb876c1c8a80000e39600028000700001afb80007000019fb80000dbc3470c854000063cb00004be10643780c1d600005fa6000160002c0005800016f859215c2c0000abce000053cc000028d6000013e1800060000f000024f6000012f8462c000022e50000a000020f600000ff3000007b56000043a0e9a80000730c0002c000380000cfac000380000bfac000780000afac00006bc18905a01475800009f280007800008f9c0000439800001fac0001e00001be700000ce5800005eac00004b40e6028d40003c000023d400000fcc000006d6000002e1c000027004a3000017604d40db80606000002b280005bd96cc2ba00205

theorem cut77 (cfg : Conditions G) : Excluded G roots 78 :=
  advance (lo := 77) cfg (cut76 cfg) part77 (by decide +kernel)

def part78 := unpack 0x1314130112ee12db12ba12a71286122d120c11f911d811b711a411831162114f112e110d10fa10e710b81097108410631042101310000fdf0fbe0fab0f8a0f690f3a0ed30ec00ead0e8c0e790e580e1b0dfa0de70dc60da50d840d710d500d2f0d0e0cd10cbe0cab0c8a0c770c560c190bf80be50bc40ba30b820b530b160b030af00ac10aa00a8d0a6c0a4b0a380a1709f609b909980985096409430922090108ee08cd08ac088b086a082d081a080707e607d307b2077507540741072006ff06de06cb06aa06890668062b061805f705d605b5059405650528050704f404e104c004ad048c044f042e041b03fa03d903b803a5038403630342030502e402c302a2028f027c025b0248022701ea01c901b60195017401530140011f00fe00dd00a0007f005e003d0000
  0x800010000200006800048b340006800047b34000253093b24a89092381000011be60001c000117ee00008ae30000f000088f5800043f180007800042fa80002138c00034000680004159034d000080f60000e00007ef700003ef300001ff87c860000d00007ad300003cfb0000700003bfb80001db980000f1c3ac30000233889d21ac83a1edc74030000c000100000e3ec000100000dfec000072f1c2c6ea6000036f180004000035fb40001ab9a0000d3a6000100000cfed000066e6800032e980001b3468b1928c000180004000030fa0000400002ffa000018bc6071780c0000bbcc0000c0000b7e800005ae400002ce9800017345826000039e8c702bba400050000b000055b150540000a7e80001c0000a3ee000050e40000e00004ef7000026f2000014b84f913010000097a60001c000093ee000048e3000023ea000011b1000038000113dc000087c6000042d4000020e2000012b04571000c00030000300001efb0000300001dfb00000fbc3cb0ea98000073c80000c00006fed000036e680001aea00003000019fb40000cb9a000063a8000038d0d2c30a40000e00002ef7000016f180000b3500000578800002fc0a9d20000ad81fc852c7000028b2800080001e00004be80000e000047e8000026f09242204000010f18000780000ff9800007b9000003ba80000e000037e600001ae400000cea000008341c70600c00002f8a000016b500000ad1400040000f000012f400007000010f4000009f82320782000003b8c0003c000033cc000017c800000ad400007000008f3000003f2000001b5000001ba04b80a06000004c5000001da800000a8a00004f40a200205

theorem cut78 (cfg : Conditions G) : Excluded G roots 79 :=
  advance (lo := 78) cfg (cut77 cfg) part78 (by decide +kernel)

def part79 := unpack 0x135613431330131d12ee12db12c812a7129412731260124d122c11e111ce11ad119a117911661153113210e710d410c110ae109b107a1067100e0ffb0fda0fc70fa60f930f800f510f140e910e7e0e6b0e4a0e290e160df50de20dcf0dbc0d7f0d6c0d4b0d1c0cd10cbe0cab0c8a0c690c560c350c220c0f0bfc0bbf0bac0b8b0b5c0b110afe0aeb0aca0aa90a7a0a670a540a330a0409f109de09bd098e097b096809470934091308d6088b0878086508440823081007fd07ce07bb07a80787075807290716070306d406b3066806550642062f061c05fb05e805c7056e055b053a0527050604f304e004bf04ac048b044e043b0428040703d8037f036c035903460333031202ff02de028502720251023e021d020a01f701d601c301a201650152013f011e00ef009600210000
  0x2800050000e0001a000129c49ea8000500006000090370000600008e36800060000c0001160700008fe23748c922a140001c000220dc0001c000218da0001c000380004181800021f885d212482850000d0001c00034000700003eab8000700004070ff43f28f883d9b4000680003c9b8000700003b9b400078000f00007541d0de0000f1c3b68e72a000096e2574929246089720587a21c8540002c0007800037d3c0001bbd6000300001b3d60001800038000a00006a71a5868360000f000066f6000033f8cb2b000070f1b706b919056000300007800030d3c000183d80002c00017bd80001800038000a00005c716d85a358000f000058f580002cf8af2c000062f17ec5d9158580003c0003000029b980001489e0000a842883c00078000600004ef3000027f89a070001e0001c00012bce000097e2481800058000f000046f58000c000044f6000023f88b8218ac000143c4c7121842250000a0001e00007e0f00003ef50000d0001c000079c1dab400030000f000038f300001cf86ee600003af0da1400034000700001a70662d000032f5000020787b01a90622a0000c0001800030000f00002c578000f00002a57800017f05da16d056e148180005800013fac0006000012fb0000500006000022f500006000020f5000011f843c0fea800050000600001cf300000ef8362a000028f09b024b07981a43800070000e0001c000780000aabc0007800009abc000063817d05a81460480e0002c000043d60003000003bd8000280003800005fa80003800004fa8000033c0ae02354000280003800002f9c00001bc0415000008f81f806d80ee01a180001c7c63c156c41a0c2419700990000003c9

theorem cut79 (cfg : Conditions G) : Excluded G roots 80 :=
  advance (lo := 79) cfg (cut78 cfg) part79 (by decide +kernel)

def part80 := unpack 0xa2f0a1c09fb09e809c709a609930972095f093e092b091808e908d608b50886081f080c07f907ca07a90796077507540725071206ff06d006af069c067b065a062b0618060505d605b505a205810560053104e604d304c004910470045d043c041b040803e703c60389037603550334031302f202c302b0029d027c026902560227020601c901a80195017401530132011f010c00dd00bc009b007a003d0000
  0x50000f00004ef50000e00004c27800025fa80007800024f9c0007800023f9800078000f000045c112da0003400010bda000087e20f2800013fc4de12a0487119840150000a0001400007ce1eb280000f3d6000380000ebdc000073cb00003be0e35600028000500001b386aca000034f60000e000032f7000018f300000cf830d6000060000e00005ce168180000b3da000340000abd4000053ca00002be0a11a00007fc1be05f613c24000300007000025709194000047ed0001c000043ee000020e68000e00001ef700000ef3400008b81f70719a0002c00006b16000033ed000018e680000bea800006f41684800070001e000027e7000140002800004601015000007f9c000053c1260380e00001bc60000e000017ed00000ae6800004e9800050000a00000780185400000be6000004e3800001e9c00003340870080c00004da0ad00328

theorem cut80 (cfg : Conditions G) : Excluded G roots 81 :=
  advance (lo := 80) cfg (cut79 cfg) part80 (by decide +kernel)

def part81 := unpack 0x13bb13a81395138213451324131112f012cf12bc129b127a123d121c120911f611e311a61185117211511130111d10fc10db109e107d106a10571036101510020fe10fce0fbb0fa80f6b0f580f370f080ebd0eaa0e890e680e550e340e130e000ded0dcc0db90d980d5b0d3a0cef0cce0cbb0ca80c870c660c530c160bf50be20bc10ba00b8d0b7a0b590b460b250ae80ad50ab40a930a720a430a0609f309e009bf0990096f095c093b091a08f908ca08b708a4088308540833082007ff07de07bd078e0751073c07290716070306f006cf06ae069b06420621060e05ed05cc05b905a6058505640551053e050f04ee04b10490047d046a044904280415040203d303b2037503540341032e02ff02ec02cb029c028902680247021801bf01ac0199017801650144010700e600c5009600210000
  0x4ff8000d000100003400026289742585a00012beb00016000127ed000092e68000b000090f6800047f340002538918238d600011ba90001a000200006800045d1148448b4000223d80003000021bda00010bcd00018000107ed000082e6800043f1090409b00002035200038000780003eebc0001f3dc000280001ebdc0001800038000d00007871dd876150000f000074f500003af8e6ae00007ef1ee87951c8dc000280001c3d60000dfcb000140000dbec00006ce60000d0001c0000d3ee0001c0000cfee00006af1a106636800032f280001c786ec1aec6404800031ea00005000060000607300002fc280005000030c0bc42e8a8000173da0003800016bdc0000b3cd000140003800015bdc00038000153dc0000afe2ac0a62a000160000a38b000050f5000027f2800014b84e5680002df0b0a268b400078000b00004af5800025f8922c000048e50000f000046f5000022f2c0001135600008fa2192800078000c000040f6000020f87e2b00003ee50000f00003cf500001df300000eb5800007ba1c928000133442c0e2d200a1f000140002000050000600003273000018d20000500001ae869219c0604178a80000bbda000380000b3dc000057cd000140003c0000a01e00004fea0001c0003800009782463800011fa80000a7c26808854000043cd000140003c0000781e00003bea0001c0003800006f81a7300000cfa800007fc1c80605400002fcd0001400028000056414470000e000012f7000009f823480001c00001fee00000ee4000008701b4d00002de0aa820705980c468000d0001c000013ee0001c00000fee00000af02100636800002f2800001350000017a01d2400026748cc1fec62a0de03650081200000385

theorem cut81 (cfg : Conditions G) : Excluded G roots 82 :=
  advance (lo := 81) cfg (cut80 cfg) part81 (by decide +kernel)

def part82 := unpack 0xed30ec00ead0e9a0e870e660e0d0dec0dd90db80d970d840d710d500d210d000ced0ccc0cab0c980c770c560c430c220c010bee0bcd0bac0b7d0b160b030af00acf0abc0a9b0a5e0a3d0a2a0a0909e809c709b40993097209510914090108ee08cd08ba0899085c083b0828080707e607c50796075907460733071206ff06de06a10680066d064c062b060a05f705d605b50594055705440523050204e104c00491047e046b043c041b040803e703c603b303a0037f036c034b030e02ed02b0028f027c0269023a021901f801d701b601a30190016f015c013b00fe00dd00bc009b005e00210000
  0x58000b0000e000180006800037d340001cf07291c5c7061b8560000dbea0001c0000d7ee00006ae50000c0001e0000cfec000068f19ad80000cbca0001c0000c7ee000062e38000e000060f700002ff18000680002eea8000173d80003800016bdc0000b3cc00005be162d80000d9c34e8c9030b8bcc2b8a8000600007000054f600006000052f600002af8a6e28b30000143940001c00013bda00009bcd00004cd50000600004af6800024f340001235400009fa25b88eca0000c0003c000113cc0001c00010bce00008be21b88206000040e60000a00003ef580001ef2c0000f35400007fa1da3000015b446b0ea1200030000380001bfb0000300001afb00000e3c3670d198000067cb0000e000063ed000030e6800017eac0003000016fb40000b39a000057ab000032d0b9c2a658000e000028f7000013f2800009b5600004b8b000029c092120002c000580001140422a000020f38000e00001ef700000ef1c00050000b00001af58000b000018f580000df83300b8a800005b8e00003fc0e302a07000014d30000b000160000250088a8000043ce00001fcc00000ed6000006e1800050000b00000af58000b000008f5800005f8130038a800001b8c00000ba7000004c3800009e018e018180000e7023a00a5000000365

theorem cut82 (cfg : Conditions G) : Excluded G roots 83 :=
  advance (lo := 82) cfg (cut81 cfg) part82 (by decide +kernel)

def part83 := unpack 0x135613431330131d130a12db12c812a7129412731260123f122c11e111ce11ad119a117911661145113210e710d410c110ae109b107a1067100e0ffb0fda0fc70fa60f930f800f510f140e910e7e0e6b0e4a0e290e160df50de20dcf0dbc0d7f0d6c0d4b0d1c0cd10cbe0cab0c8a0c690c560c350c220c0f0bfc0bbf0bac0b8b0b5c0b110afe0aeb0aca0aa90a7a0a670a540a330a0409f109de09bd098e097b096809470934091308d6088b0878086508440823081007fd07ce07bb07a80787075807290716070306d406b3066806550642062f061c05fb05e805c7056e055b053a0527050604f304e004bf04ac048b044e043b0428040703d8037f036c035903460333031202ff02de028502720251023e021d020a01f701d601c301a201650152013f011e00ef009600210000
  0x2800050000a0001c0003400024f892d500006000090370000600008e368000600008c038000600008fe23748b922a140001c000220dc0001c000218da0001c0002100c0001c00021f885d20e482850000d0001c00034000700003eab8000700004070ff43f28f883d9b4000680003c9b8000700003b9b400078000f00007541d0de0000f1c3b68e70a000096e2574949246089720587a21c8540002c0007800037d3c0001bbd6000300001b3d60001800038000a00006a71a5868360000f000066f6000033f8cb0b000070f1b706b819056000300007800030d3c000183d80002c00017bd80001800038000a00005c716d85a358000f000058f580002cf8af0c000062f17ec5d8158580003c0003000029b980001489e0000a842883c00078000600004ef3000027f89a070001e0001c00012bce000097e2481800058000f000046f58000c000044f6000023f88b8218ac000143c4c7121842250000a0001e00007e0f00003ef50000d0001c000079c1dab400030000f000038f300001cf86ee600003af0da5400034000700001a70662d000032f5000020787b21a90622a0000c0001800030000f00002c578000f00002a57800017f05da16d056e148180005800013fac0006000012fb0000500006000022f500006000020f5000011f843c0fea800050000600001cf300000ef8362a000028f09b024b07981a43800070000e0001c000780000aabc0007800009abc000063817d05a81460480e0002c000043d60003000003bd8000280003800005fa80003800004fa8000033c0ae02354000280003800002f9c00001bc0415000008f81f806d80ee01a180001c7c63c156c41a0c2019700992000003c8

theorem cut83 (cfg : Conditions G) : Excluded G roots 84 :=
  advance (lo := 83) cfg (cut82 cfg) part83 (by decide +kernel)

def part84 := unpack 0xa2f0a1c09fb09e809c709a609930972095f093e092b091808e908d608b50886081f080c07f907ca07a90796077507540725071206ff06d006af069c067b065a062b0618060505d605b505a205810560053104e604d304c004910470045d043c041b040803e703c60389037603550334031302f202c302b0029d027c026902560227020601c901a80195017401530132011f010c00dd00bc009b007a003d0000
  0x50000f00004ef50000e00004c27800025fa80007800024f9c0007800023f9800078000f000045c112da0003400010bda000087e20f2800013fc4de12a4487119840150000a0001400007ce1eb280000f3d6000380000ebdc000073cb00003be0e35600028000500001b386aca000034f60000e000032f7000018f300000cf830d6000060000e00005ce168180000b3da000340000abd4000053ca00002be0a11a00007fc1be05f613ca0000300007000025709194000047ed0001c000043ee000020e68000e00001ef700000ef3400008b81f70719a0002c00006b16000033ed000018e680000bea800006f41694000070001e000027e7000140002800004641015000007f9c000053c1260380e00001bc60000e000017ed00000ae6800004e9800050000a00000790185400000be6000004e3800001e9c00003340870080c00004da0ad00309

theorem cut84 (cfg : Conditions G) : Excluded G roots 85 :=
  advance (lo := 84) cfg (cut83 cfg) part84 (by decide +kernel)

def part85 := unpack 0x13bb13a81395138213451324131112f012cf12bc129b127a123d121c120911f611e311a61185117211511130111d10fc10db109e107d106a10571036101510020fe10fce0fbb0fa80f6b0f580f370f080ebd0eaa0e890e680e550e340e130e000ded0dcc0db90d980d5b0d3a0cef0cce0cbb0ca80c870c660c530c160bf50be20bc10ba00b8d0b7a0b590b460b250ae80ad50ab40a930a720a430a0609f309e009bf0990096f095c093b091a08f908ca08b708a4088308540833082007ff07de07bd078e0751073c07290716070306f006cf06ae069b06420621060e05ed05cc05b905a6058505640551053e050f04ee04b10490047d046a044904280415040203d303b2037503540341032e02ff02ec02cb029c028902680247021801bf01ac0199017801650144010700e600c5009600210000
  0x53f8000d000120003400026289742585a00012beb00016000127ed000092e68000b000090f6800047f340002538919238d600011ba80001a000240006800045d1148448b4000223d80003000021bda00010bcd00018000107ed000082e6800043f1092409b00002035000038000780003eebc0001f3dc000280001ebdc0001800038000d00007871dd876150000f000074f500003af8e6ae00007ef1ee87951c8dc000280001c3d60000dfcb000140000dbec00006ce60000d0001c0000d3ee0001c0000cfee00006af1a106636800032f280001c786ec1aec6404000031ea40005000060000607300002fca80005000030c8bc42e8a8000173da0003800016bdc0000b3cd000140003800015bdc00038000153dc0000afe2ac8a62a000160000a38b000050f5000027f2800014b84e5680002df0b0a268b400078000b00004af5800025f8922c000048e50000f000046f5000022f2c0001135600008fa2192800078000c000040f6000020f87e2b00003ee50000f00003cf500001df300000eb5800007ba1c928000133442c0e2d000a9f000140002800048000600003273000018d24000500001ae869219c0604178a80000bbda000380000b3dc000057cd000140003c0000a01e00004fea0001c0003800009782463800011fa80000a7c26908854000043cd000140003c0000781e00003bea0001c0003800006f81a7300000cfa800007fc1c90605400002fcd0001400028000056014470000e000012f7000009f823490001c00001fee00000ee4800008701b4d00002de0aa820705980c468000d0001c000013ee0001c00000fee00000af02100636800002f2800001352000017a01d2000026748cc1fec62a0de43650081000000385

theorem cut85 (cfg : Conditions G) : Excluded G roots 86 :=
  advance (lo := 85) cfg (cut84 cfg) part85 (by decide +kernel)

def part86 := unpack 0xed30ec00ead0e9a0e870e660e0d0dec0dd90db80d970d840d710d500d210d000ced0ccc0cab0c980c770c560c430c220c010bee0bcd0bac0b7d0b160b030af00acf0abc0a9b0a5e0a3d0a2a0a0909e809c709b40993097209510914090108ee08cd08ba0899085c083b0828080707e607c50796075907460733071206ff06de06a10680066d064c062b060a05f705d605b50594055705440523050204e104c00491047e046b043c041b040803e703c603b303a0037f036c034b030e02ed02b0028f027c0269023a021901f801d701b601a30190016f015c013b00fe00dd00bc009b005e00210000
  0x58000b0000e000180006000037d300001cf47281c5c7061b8560000dbea0001c0000d7ee00006ae50000d0001e0000cfed000068f19ada0000cbca0001c0000c7ee000062e38000e000060f700002ff18000600002ee28000173da0003800016bdc0000b3cd00005be162da0000d9c34e0c9230b8bcc2b8a8000600007000054f600006000052f600002af8a6e28b30000143960001c00013bda00009bcd00004cd58000600004af6800024f340001235600009fa25b88ecb0000c0003c000113cc0001c00010bce00008be21b88206000040e60000a00003ef580001ef2c0000f35400007fa1dab000015b446a0ea1200030000380001bfb0000300001afb00000e3c3670d198000067ca0000e000063ed000030e6800017ea80003000016fb40000b39a000057aa000032d0b9c2a650000e000028f7000013f2c00009b5400004b8a000029c092120002c000580001148422a000020f38000e00001ef700000ef1c00050000b00001af58000b000018f580000df83320b8a800005b8e00003fc0e302a07000014d30000b000160000252088a8000043ce00001fcc00000ed6000006e1800050000b00000af58000b000008f5800005f8132038a800001b8c00000ba7000004c3800009e018e018180000e7023b00a5000000365

theorem cut86 (cfg : Conditions G) : Excluded G roots 87 :=
  advance (lo := 86) cfg (cut85 cfg) part86 (by decide +kernel)

def part87 := unpack 0x120c11f911e611b711961183117011411120110d10fa10e710d410c1109210471034102110000fd10fbe0fab0f8a0f5b0f1e0f0b0ef80ec90eb60e950e660e530e400e110dfe0ddd0dae0d9b0d880d590d460d250d120cf10cde0cbd0c720c5f0c4c0c2b0c180bf70bba0b8b0b780b650b360b230b020aef0ace0abb0a9a0a4f0a3c0a290a0809f509d409970968095509340921090008ed08cc08b90898084d083a081907f807e507c407b107900761074e072d071a06f906ca067f066c065906380625060405f105d005af059c0589057605390526050504f204d10494043b04280415040203d303b2039f038c035d034a032902fa02e702d402a5029202710242022f021c020901cc01b9019801850164012700ce00210000
  0x60001e0003400022d48a17800044f9800078000e00008752185e00010be60000e0001c00038000f0001e00010063f8bc00020f882d20587e03800070001e0000f7e700007cf1eb4e0001c000780003bf9c0001e3c76e380003ef8f3c3ae9800050000f00007351c85e000280001c3d40000e3e37e1800058000f00006d51b05e0002c0001abd60000d7e34e1800038000700006751985e000200001905e0001c000189d0000200001815e0000cbe31e0c302fa2400038000f00005cf38000f00005af380002ef8b6c2c81c00017bc58c3000070000e0000aca2a8bc00048000298bc0003800028ba40004800027abc000153c52c14244e44000070001e000097e70001e000093e700004cf12984803800026f88f860001e00008aaf000100000870900012000083280001e00007e2f000044c10a44080f90e0003c0000f15e000077e700010000073090001200006fe8000038f0da0e000240000d250000240000cbd0000067e18c9c0000f7c3ac0d643083000070001e00005be70001e000057e70001e0000522f000028f38000a0001e0002800009ac257090d40003c00008bcc0003c000083cc000047e10d83f4700002ef0b2c2aa09d81e03800070001e0003c00006cc1a1780000cf9c00078000f000017f05a120003c000053cc00002be09e1c00078000f000011f042500003c00003bcc00001fe06e1c00050000f0001400001760530126a0001e00000fe70001e00000be7000008f01ac04a300000e78318094819001a1c000233c88e213474c1bac68a15e44680bdc1d40080c000003cc

theorem cut87 (cfg : Conditions G) : Excluded G roots 88 :=
  advance (lo := 87) cfg (cut86 cfg) part87 (by decide +kernel)

def part88 := unpack 0x6f606e306d006bd06aa0697068406470634061305ac05990578056505440531051e04fd04ea04c9048c0479046604450432041103d4037b035a03470334030502e402d102b0028f0260023f022c0219020601c901a80195017401530140011f00fe00eb00ca00a9005e003d0000
  0x2800050000a000160003c00078000700003270c5830578000b00002e3580001b586b21a4066e17985a2a0001a000057ed0001c000053ee000100003c00009bd00001c000093d000004fe12c84608000120003c000083d20001c00007bd2000043e0fc03a0900002cf0ab828d08a41c8600000df1800070000f000019f0619c00002fed0001c00002bee000014e680000b7026ad000012d300009000100003000004240f80390e00001bed0001c000017ee00000ae68000f000008f6000003f340007800002fb00000139a000019c04e00d201c3400000b4c000035a08b80206

theorem cut88 (cfg : Conditions G) : Excluded G roots 89 :=
  advance (lo := 88) cfg (cut87 cfg) part88 (by decide +kernel)

def part89 := unpack 0x717070406e306d006bd068e066d065a0647062605f705e405d105a205810528050704f404e104ce04ad047e044f042e040d03fa03e703c603b30392035503420321030002d102b0029d028a0269023a0219020601e501c401a301740161014e011f00fe00eb00ca00a9007a00590000
  0x38000f000036f38000f0001e000069219c3c0000cbce000280007800017fa80000c3c2eb50000900010000059215c300000abce00006fe1ae062c16a85207000028e30000f000100003c000093d000004be11ca000009bc2253000010f1c0000834e00034000780000efb4000780000dfb400007bc1c906a1a00030000063da00002fcd000019e0594e00002ba6000160003c00004bd6000027e08d2c000043940002c00003bda00001bcd00000cd5000007e8176a000120002000002640886000003f9c0007000002fb80000138e00000dc01a9c00000b4c00004fa0fe028e05280206

theorem cut89 (cfg : Conditions G) : Excluded G roots 90 :=
  advance (lo := 89) cfg (cut88 cfg) part89 (by decide +kernel)

def part90 := unpack 0x717070406e306d006bd068e066d065a0647062605f705e405d105a205810528050704f404e104ce04ad047e044f042e040d03fa03e703c603b30392035503420321030002d102b0029d028a0269023a0219020601e501c401a301740161014e011f00fe00eb00ca00a9007a00590000
  0x48000f000036f48000f0001e000068e19b3c0000cbd2000280007800017fa80000c3c2eb5000070000c000058e15b300000abd200006fe1ae063016a85209000028e40000f0000c0003c000093cc00004be11b9800009bc2254000010f240000835200034000780000efb4000780000dfb400007bc1c70699a00030000063da00002fcd000019e0595200002ba8000160003c00004bd6000027e08d2c000043940002c00003bda00001bcd00000cd5000007e8176a0000e00018000025c0866000003fa40007000002fb80000139200000dc01aa400000b5000004fa0fe029205280208

theorem cut90 (cfg : Conditions G) : Excluded G roots 91 :=
  advance (lo := 90) cfg (cut89 cfg) part90 (by decide +kernel)

def part91 := unpack 0x1630161d160a15db15ba15a71594157315441531151014e114ce14bb149a146b14581437140813f513e213cf13ae13711350133d132a130912e812d512c212a1127212351222120f11ee11cd11ba11a711861157111a110710f410d310b2109f108c106b103c0fff0f7c0f5b0f480f350f220f0f0efc0ecd0e820e610e4e0e3b0e1a0deb0dca0db70d960d750d540d170cf60ce30cd00cbd0caa0c970c680c1d0bfc0be90bd60bb50b860b650b520b310b100aef0ab20a910a7e0a6b0a580a450a320a0309b809970984097109500921090008ed08cc08ab088a084d083a0827080607d707b607a3078207610740071106fe06eb06ca069b067a066706460625060405d5059805850572055f054c0539050a04bf049e048b047804570428040703f403d303b2039103540341032e030d02de02bd02aa0289026802470218020501f201d101a20181016e014d012c010b00dc009f008a00750000
  0xd0001e0003c0002ad0aa17800054fb400078000f0000a6a7000053f94b4b0001e000147eb0000a4f28b9a0003c000780004fdb8000283c9eb50000f00009cf500004ef937cd0001c00038000780004b83c000266c98a2581c00012bed0001c0002800024ad4000123ee000100002400023bd000011fe46ca000024fc9022301c000380005000044da8000223dc000180003800042f9800021bc8473000045790e64183800050000e000080a580003ffa800078000e00007cf700003ef8f7aa000081f1fb47ab50000567951c50d93544a291664110f20d000078e600008000100002000070000f000073f1cb1c0000ece3ab0e8a38a200001c3da000280007800036fa80001bbc6cb5000035f340005000034da80001a3d00000cfc800006fe1a886606800032eb00004800090001200038000780003078bf8e00006371898615179120000bbed000140003c00016bd40000b7e2cda80001639a0002800015ad40000abe9000054e480002e70ae42983400014b58000180003000060001c0003c000137c4cc7000028489f02728968600004af68000a0001e00008fea000048f11ad400008bcd000140000876a000042f3000020f1800012784431001a0002c000780001efac0000fbc3ca580001df28000580001cfb40000e39a00006faa00003ad0dad40002c0007800019fac0000d3c32a5800018f280005800017fb40000bb9a00005baa000030d0b2d400007fa1ac8570c0000e0001c00038000e0001e00004de12e380000a6428809d42443800011fb400050000f000020f5000010f83f6a00001ee68000a00001cb500000df9c00006b8e000045c0e98320d000160003c00005bd600002fe0ad2c000053940002c00004bda000023cd000010d5000009e81f6a000160003c000033d600001be05d2c00002b940002c000023da00000fcd000006d5000004e80b6a000018d03a40486002cfc016be0000efa3248a30153806c0118024c

theorem cut91 (cfg : Conditions G) : Excluded G roots 92 :=
  advance (lo := 91) cfg (cut90 cfg) part91 (by decide +kernel)

def part92 := unpack 0x98a097709640927090608f308d208b1089e088b085c0849082807f907d807c507b20791077e075d0720070d06ec06cb069c06510630061d060a05db05c805a70578055705360515050204ef04c004ad048c045d043c041b03fa03e703d403b30392037f036c033d031c02df02be02ab0298027702480227020601f301e001b10190016f014e011100fe00dd00bc009b007a004b0000
  0x2000030000700004a8125c4864800023fac0007000022fb8000113960003c000780002168838e0001e00007fe9000040f0f91000007bcb0000c0001c0000ebcc0001c0000e3ce000077e1cb86e060001c00006bee000034e400001b706709000046e10e83c80c8d6000063aa0001e0003c0000bf82ed78000800002cf4000016f8566b00002ae6000014eb00000a314000180003800013384ac90001e000047e9000024f08910000043cc000020d600000fe2800038000f00001c8780000df9c00060000c000019a0621600002fe700001df0698160380000af1800068000f000012f6800009f8230d000010e3800007e9800060000c00000da03216000017e600000ae3800004e9c00005340e70200c0003800001bdc00000bc8000004d5800001e2c00001f00284800018604f60f40026a

theorem cut92 (cfg : Conditions G) : Excluded G roots 93 :=
  advance (lo := 92) cfg (cut91 cfg) part92 (by decide +kernel)

def part93 := unpack 0x98a097709640927090608f308d208b1089e088b085c0849082807f907d807c507b20791077e075d0720070d06ec06cb069c06510630061d060a05db05c805a70578055705360515050204ef04c004ad048c045d043c041b03fa03e703d403b30392037f036c033d031c02df02be02ab0298027702480227020601f301e001b10190016f014e011100fe00dd00bc009b007a004b0000
  0x2400030000700004a9125c4864000023fac0007000022fb8000113960003c000780002168838e0001e00007fe8000040f0f91200007bcb0000c0001c0000ebcc0001c0000e3ce000077e1cb86e060001c00006bee000034e480001b706728000046e10e83c90c8d6000063aa0001e0003c0000bf82ed78000900002cf4800016f8566b00002ae6000014eb00000a314000180003800013384ac80001e000047e8000024f08912000043cc000020d600000fe2800038000f00001c9780000df9c00060000c000019a0625600002fe700001df0698160380000af1800068000f000012f6800009f8232d000010e3800007e9800060000c00000da03256000017e600000ae3800004e9c00005340e70200c0003800001bdc00000bc9000004d5800001e2c00001f00294000018604f60f48026a

theorem cut93 (cfg : Conditions G) : Excluded G roots 94 :=
  advance (lo := 93) cfg (cut92 cfg) part93 (by decide +kernel)

def part94 := unpack 0x13351322130f12ee12cd12ba12991278126512441231121011e111ce11bb11a8119511821153110810f510e210b310a0107f106c104b100e0ffb0fe80fd50f980f850f720f430f140e910e7e0e6b0e4a0e290dfa0de70dd40db30d840d710d5e0d3d0d0e0cfb0ce80cc70cb40c930c560c0b0bf80be50bc40ba30b900b6f0b5c0b490b360af90ae60ac50a960a4b0a380a250a0409e309d009af099c0989097609390926090508d6088b087808650852083f081e080b07ea0791077e075d074a07290716070306e206cf06ae0671065e064b062a05fb05a2058f057c0569055605350522050104a80495047404610440042d041a03f903e603c50388037503620341031202b902a6029302720251023e022b01fc01e901d601b50186015701440131010200e1009600210000
  0x14000280005800049e2400024ad40002c0002431000011f6a0001e00011b6f0001e0001176f00008c922a140002c00058000b0001e0003c000216c8457800044790f44339062b0001800030000206480860000b00007ef58000b00007c5780003fd8fae3db28000400009000160000f323c40ee4f0001e0002c0001d58742580003b78e6ea000095f252c91923a089720987a21c8540003c0004000037ca00001b8de0000e063683c00078000800006af4000035f8d2090001e0002400019bd20000cfe3282000050000f000062f50000b000060f5800031f8c362f8a80001b3c68919205e360000a0001e0000b78f00005af50000b000058f500008000120003000015a4558150960003c00014bd60000a7e28ba8000173c59b15dc50150000b0001e00009b8f00004cf58000a00004af58000800012000300001224478118940003c000113d400008be21bac00013bc4ba125c4215800080001000020000780001ea3c000780001da3c00010383fd0fb03c90e810000280000e3d40002c0000dbd6000300004000019fb00004000018fb00000d3c32e0c358000300004000016fa00000bbc2c1600001cf86f61ad05f015aa4000480009000120003c0000991e0003c0000911e000053c14684f812c0460900014000043ea0001600003feb0001800024000073d80002400006bd800003be0df033ac000180002400005bd200002fe0a8b000008bc20b07a81890515000030000780000883c000043d8000340007000007701a8d000100003c00002bd0000017e04ca0000033c08660000d0001c00000dc028b4000013d8000025e07b00e6018b00001c7c5dc13ec41a0aa4138009cc000003c7

theorem cut94 (cfg : Conditions G) : Excluded G roots 95 :=
  advance (lo := 94) cfg (cut93 cfg) part94 (by decide +kernel)

def part95 := unpack 0xa920a7f0a5e0a4b0a2a0a1709f609e309d009af099c097b093e092b091808e908d608b50886081f080c07f907ca07a90796077507540725071206ff06d006af069c067b065a062b0618060505d605b505a205810560053104e604d304c004910470045d043c041b040803e703c60389037603550334031302f202c302b0029d027c026902560227020601c901a80195017401530132011f010c00dd00bc009b007a003d0000
  0x300007800028fb00004800027fb00004000026fb000068000f00004af68000f000048f6800025f893623d3400078000f000045b1129a0003400010bda000087e20f3000014bc50e13a44c8119840160000c0001800007d21ec300000f3d4000380000ebdc000073ca00003be0e35400030000600001b486b0c000034f58000e000032f7000018f2c0000cf830d5800080001200005d2168200000b3da000340000abd8000053cc00002be0a15a00007fc1bd85f413b1c000400009000025909218000047ed0001c000043ee000020e68000e00001ef700000ef3400008b81f90721a0002800006ad4000033ed000018e680000beb000006f41663800090001e000027e9000180003000004581016000007fa4000053c1280381200001bc800012000017ed00000ae6800004ea000060000c00000760185800000be8000004e4800001ea400003340890081000004da0ae002e6

theorem cut95 (cfg : Conditions G) : Excluded G roots 96 :=
  advance (lo := 95) cfg (cut94 cfg) part95 (by decide +kernel)

def part96 := unpack 0x12f512e212cf12ae128d127a125912461233122011e311d011af11801135111410f310e010cd10ba107d105c1049102810070ff40fd30fb20f750f620f410f200eff0ed00ebd0eaa0e970e5a0e390e260e050de40dd10db00d8f0d520d3f0d1e0cfd0cdc0cad0c9a0c870c660c450c320bf50bd40bc10ba00b7f0b6c0b590b380b250b040ac70ab40a930a720a510a2209e509d209bf099e096f094e093b091a08f908d808a90896088308620833081207ff07de07bd079c076d0730071b070806f506e206cf06ae068d067a0621060005ed05cc05ab05980585056405430530051d04ee04cd0490046f045c04490428040703f403e103b20391035403330320030d02de02cb02aa027b02680247022601f7019e018b017801570144012300e600c500a400750000
  0x17be000340007800048f3c000243da0003000023bda0002000048000e00008c922e08a160000f000088f6000044f90e8d000092f23f08d42189a00010bc6000084d38000d0000c0003400020b08152005a0000ffea000140000fbed00007ce68000a00007af680003cf340001fb87b61e094000300001dbcc0000ebca000074d500003be8e7870001a000180006800038e0e0a378b40001bbd60002c0001b3da0000d7cd000160000d3ed000068e6800036f0d4c3392c0006000032f98000193960000c7ab000066d18b0e00030000400002fca0000179980003000018185d3170580000b7ed0001c0000b3ee000058e68000c0001c0000abee0001c0000a7ee000056f151852160000a000050b5000027fb000013b980000a3c26a3400016b85741305a0003c0005000024fa800012bc4815800023f300006000022fac00011394000087aa000046d108d80003c000580001ffac000103c3e1500001ef30000600001dfa80000eb96000073ab00003cd0e0d8000097a20d86f47005ff8000c0000c000300004000018ca00000c30c000300000d343370c982f30b85800005bed0001c000057ee00002ae68000c0001e00004e0f000026f60000a00016000049611d1800008bd8000051e12b0422c000020e68000c0001e00003a0f00001cf60000a0001600003560cd18000063d800003de0db02e2c000016e68000c00018000028e09ab80007000008fb800004bc10c30000e00000ef7000006f1800003f80cc6800016705380fc82b005ab400068000e000008f70000e000006f7000004f80ea0293400001398000007a600000ad00b0e000127a41e0e5630d06cc1aa00207

theorem cut96 (cfg : Conditions G) : Excluded G roots 97 :=
  advance (lo := 96) cfg (cut95 cfg) part96 (by decide +kernel)

def part97 := unpack 0xdec0dd90dc60db30d920d7f0d5e0d050ce40cd10cb00c8f0c7c0c5b0c3a0c270c060be50bd20bbf0b900b6f0b5c0b3b0b1a0aeb0ad80ab70a960a830a620a410a1209ab0998098509640951093008f308d208bf089e087d085c08490828080707e607a9079607830762074f072e06f106d006bd069c067b065a062b05ee05db05c805990578056505440523051004ef04ce04910470045d043c041b03fa03d903c603a5038403630342030502f202df02be02ab028a024d022c021901f801d701b601a3018201610140010300f000cf00ae008d006c003d0000
  0x800010000200006800034bb40006800033bb40001b306bb1aa8689198100000cbe70001c0000c7ee000062e38000f000060f580002ff1c000780002efa80001738e00034000680002d58b34d000058f60000e000056f700002af3000015f854860000d000052d3800028fb00007000027fb800013b980000a1c26c30000193861d17ac5ba14d84c038000c00010000093ec0001000008fec00004af122c46a6000022f1c0004000021fb400010b9a000083a70001000007fed00003ee680001ee9c000113440b0f28e0001c000400001cfa0000400001bfa00000ebc3860d80e00006bcc0000e000067e8000032e4000018e9c0000d343026000025e877017b2400050000b00002db0b054000057e80001c000053ee000028e40000e000026f7000012f200000ab827909010000047a70001c000043ee000020e380000fea000007b1000038000073dc000037c700001ad400000ce2000008b01d60600e00030000380000afb00003800009fb000005bc14b04a98000023c80000e00001fed00000ee6800006ea00003800005fb400002b9a000013a8000010d032c08a40000e000006f7000002f1c0000135000000788000007c0099200005d80bc802e6

theorem cut97 (cfg : Conditions G) : Excluded G roots 98 :=
  advance (lo := 97) cfg (cut96 cfg) part97 (by decide +kernel)

def part98 := unpack 0x13351322130f12ee12cd12ba1299127812651252123f122c121911ea119f118c116b11581137110810f510e210b310a0107f106c104b100e0ffb0fe80fd50f980f850f720f430f140e910e7e0e6b0e4a0e290dfa0de70dd40db30d840d710d5e0d3d0d0e0cfb0ce80cc70cb40c930c560c0b0bf80be50bc40ba30b900b6f0b5c0b490b360af90ae60ac50a960a4b0a380a250a0409e309d009af099c0989097609390926090508d6088b087808650852083f081e080b07ea0791077e075d074a07290716070306e206cf06ae0671065e064b062a05fb05a2058f057c0569055605350522050104a80495047404610440042d041a03f903e603c50388037503620341031202b902a6029302720251023e022b01fc01e901d601b50186015701440131010200e1009600210000
  0x14000280005800049e2400024ad40002c0002431000011f6a000160002c00058000f0001e000115644abc000237c8ca22d888158000f000086b78000f000084b7800042c9070a0001800030000206480860000b00007e578000b00007cf580003fd8fae3db28000400009000160000f323c40ee4f0001e0002c0001d5c742580003b78e6ca000095f252c91923a087720987a21c8540003c0004000037ca00001b8de0000e063683c00078000800006af4000035f8d2090001e0002400019bd20000cfe3282000050000f000062f50000b000060f5800031f8c362f8a80001b3c68919205e360000a0001e0000b78f00005af50000b000058f500008000120003000015a4558150960003c00014bd60000a7e28b28000173c59b15d850150000b0001e00009b8f00004cf58000a00004af58000800012000300001224478118940003c000113d400008be21b2c00013bc4ba12584215800080001000020000780001ea3c000780001da3c00010383fd0fb03c90e810000280000e3d40002c0000dbd6000300004000019fb00004000018fb00000d3c32e0c358000300004000016fa00000bbc2c1600001cf86f61ad05f015aa4000480009000120003c0000991e0003c0000911e000053c14684f812c0460900014000043ea0001600003feb0001800024000073d80002400006bd800003be0df033ac000180002400005bd200002fe0a8b000008bc20b07a81890515000030000780000883c000043d8000340007000007701a8d000100003c00002bd0000017e04ca0000033c08760000d0001c00000dc028b4000013d8000025e07b80e6018b00001c7c5dc13ec41a0aa41380098e000003c6

theorem cut98 (cfg : Conditions G) : Excluded G roots 99 :=
  advance (lo := 98) cfg (cut97 cfg) part98 (by decide +kernel)

def part99 := unpack 0xa920a7f0a5e0a4b0a2a0a1709f609e309d009af099c097b093e092b091808e908d608b50886081f080c07f907ca07a90796077507540725071206ff06d006af069c067b065a062b0618060505d605b505a205810560053104e604d304c004910470045d043c041b040803e703c60389037603550334031302f202c302b0029d027c026902560227020601c901a80195017401530132011f010c00dd00bc009b007a003d0000
  0x300007800028fb00004800027fb00004000026fb000068000f00004af68000f000048f6800025f893623d3400078000f000045b1129a0003400010bda000087e20f3000014bc50e13a44c8119c40160000c0001800007d21ec300000f3d4000380000ebdc000073ca00003be0e35400030000600001b486b0c000034f58000e000032f7000018f2c0000cf830d5800080001200005d2168200000b3da000340000abd8000053cc00002be0a15a00007fc1bd85f413b98000400009000025909218000047ed0001c000043ee000020e68000e00001ef700000ef3400008b81f90721a0002800006ad4000033ed000018e680000beb000006f41673000090001e000027e90001800030000045c1016000007fa4000053c1280381200001bc800012000017ed00000ae6800004ea000060000c00000770185800000be8000004e4800001ea400003340890081000004da0ae002c7

theorem cut99 (cfg : Conditions G) : Excluded G roots 100 :=
  advance (lo := 99) cfg (cut98 cfg) part99 (by decide +kernel)

def part100 := unpack 0x12f512e212cf12ae128d127a125912461233122011e311d011af11801135111410f310e010cd10ba107d105c1049102810070ff40fd30fb20f750f620f410f200eff0ed00ebd0eaa0e970e5a0e390e260e050de40dd10db00d8f0d520d3f0d1e0cfd0cdc0cad0c9a0c870c660c450c320bf50bd40bc10ba00b7f0b6c0b590b380b250b040ac70ab40a930a720a510a2209e509d209bf099e096f094e093b091a08f908d808a90896088308620833081207ff07de07bd079c076d0730071b070806f506e206cf06ae068d067a0621060005ed05cc05ab05980585056405430530051d04ee04cd0490046f045c04490428040703f403e103b20391035403330320030d02de02cb02aa027b02680247022601f7019e018b017801570144012300e600c500a400750000
  0x18be000340007800048f3c000243da0003000023bda0002000048000e00008c922e08a160000f000088f6000044f90e8d000092f23f08d42189a00010bc7000084d30000d0000e0003400020b08152005a0000ffea000140000fbed00007ce68000a00007af680003cf340001fb87b71e094000300001dbce0000ebca000074d500003be8e7860001a0001c0006800038e0e0a378b40001bbd60002c0001b3da0000d7cd000160000d3ed000068e6800036f0d4e3392c0006000032f9c000193960000c7ab000066d18b0c00030000400002fca0000179d800030000181c5d3170580000b7ed0001c0000b3ee000058e68000c0001c0000abee0001c0000a7ee000056f151c52160000a000050b5000027fb000013b980000a3c26a3400016b85741305a0003c0005000024fa800012bc4815800023f300006000022fac00011394000087aa000046d108d80003c000580001ffac000103c3e1500001ef30000600001dfa80000eb96000073ab00003cd0e0d8000097a20d86f460063f8000c000180001c0004000018ca00000c30e000300000d343370c982f30b85800005bed0001c000057ee00002ae68000c0001e00004e0f000026f60000a00016000049611d1c00008bd8000051e12b8422c000020e68000c0001e00003a0f00001cf60000a0001600003560cd1c000063d800003de0db82e2c000016e68000c00018000028c09ab80007000008fb800004bc10c38000e00000ef7000006f1c00003f80cc6800016705380fc82b005ab400068000e000008f70000e000006f7000004f80ea0293400001398000007a700000ad00b0c000127a41e0e5630d06ce1aa00206

theorem cut100 (cfg : Conditions G) : Excluded G roots 101 :=
  advance (lo := 100) cfg (cut99 cfg) part100 (by decide +kernel)

def part101 := unpack 0xdec0dd90dc60db30d920d7f0d5e0d050ce40cd10cb00c8f0c7c0c5b0c3a0c270c060be50bd20bbf0b900b6f0b5c0b3b0b1a0aeb0ad80ab70a960a830a620a410a1209ab0998098509640951093008f308d208bf089e087d085c08490828080707e607a9079607830762074f072e06f106d006bd069c067b065a062b05ee05db05c805990578056505440523051004ef04ce04910470045d043c041b03fa03d903c603a5038403630342030502f202df02be02ab028a024d022c021901f801d701b601a3018201610140010300f000cf00ae008d006c003d0000
  0x800010000200006800034b340006800033b340001b306bb1aa8689198100000cbe60001c0000c7ee000062e30000f000060f580002ff18000780002efa80001738c00034000680002d58b34d000058f60000e000056f700002af3000015f854860000d000052d3000028fb00007000027fb800013b980000a1c26c30000193861d17ac5ba14dc4c030000c00010000093ec0001000008fec00004af122c46a6000022f180004000021fb400010b9a000083a60001000007fed00003ee680001ee98000113440b0f28c00018000400001cfa0000400001bfa00000ebc3870d80c00006bcc0000c000067e8000032e4000018e980000d343026000025e877017ba400050000b00002db0b054000057e80001c000053ee000028e40000e000026f7000012f200000ab827909010000047a60001c000043ee000020e300000fea000007b1000038000073dc000037c600001ad400000ce2000008b01d70600c00030000300000afb00003000009fb000005bc14b04a98000023c80000c00001fed00000ee6800006ea00003000005fb400002b9a000013a8000010d032c08a40000e000006f7000002f180000135000000788000007c009d200005d80bc802c7

theorem cut101 (cfg : Conditions G) : Excluded G roots 102 :=
  advance (lo := 101) cfg (cut100 cfg) part101 (by decide +kernel)

def part102 := unpack 0x1314130112ee12db12ba12a71278126512441231121011fd11c011ad118c117911581145110810f510e210b310a0107f106c104b100e0ffb0fe80fd50f980f850f720f430f140e910e7e0e6b0e4a0e290dfa0de70dd40db30d840d710d5e0d3d0d0e0cfb0ce80cc70cb40c930c560c0b0bf80be50bc40ba30b900b6f0b5c0b490b360af90ae60ac50a960a4b0a380a250a0409e309d009af099c0989097609390926090508d6088b0878086508440823081007fd07ce07bb07a80787075807290716070306d406b3066806550642062f061c05fb05e805c7056e055b053a0527050604f304e004bf04ac048b044e043b0428040703d8037f036c035903460333031202ff02de028502720251023e021d020a01f701d601c301a201650152013f011e00ef009600210000
  0xa00014000280005800048cac0005800048791f6a0001600011b870001e0001176f0000c00011964549130a0001600010f860001e00010b6f0000e00010d64249070a0001800030000205c80660000b00007ef58000b00007c5780003fd8fb23dc28000300007000160000f2e3c30ee6f0001e0002c0001d60743580003b78e72a000094f24ec92923a088720987a31c8540003c0003000037b980001b89e0000e043683c00078000600006af3000035f8d2070001e0001c00019bce0000cfe3281800050000f000062f50000b000060f5800031f8c362f8a80001b3c68719185e260000a0001e0000b78f00005af50000b000058f5000060000e00030000159c556150d60003c00014bd60000a7e28ca8000173c59b15e450150000b0001e00009b8f00004cf58000a00004af5800060000e00030000121c476118d40003c000113d400008be21cac00013bc4ba126442158000c0001e00007e0f00003ef60000d0001c000079c1da3400030000f000038f300001cf86ee600003af0da1800034000700001a70662d000032f6000020787b01a90622c0000c0001800030000f00002c478000f00002a47800017f05da16e056e148180005000013fa80005800012fac000600006000022f600006000020f6000011f843c0feb000060000600001cf300000ef8362c000028f09ac24a07981a53800070000e0001c000780000aa3c0007800009a3c000063817d05b01460480e00028000043d40002c00003bd6000300003800005fb00003800004fb0000033c0ae02358000300003800002f9c00001bc0416000008f81f606d00ee01a980001c7c5dc13ec41a0c2419700990000003c9

theorem cut102 (cfg : Conditions G) : Excluded G roots 103 :=
  advance (lo := 102) cfg (cut101 cfg) part102 (by decide +kernel)

def part103 := unpack 0xa2f0a1c09fb09e809c709a609930972095f093e092b091808e908d608b50886081f080c07f907ca07a90796077507540725071206ff06d006af069c067b065a062b0618060505d605b505a205810560053104e604d304c004910470045d043c041b040803e703c60389037603550334031302f202c302b0029d027c026902560227020601c901a80195017401530132011f010c00dd00bc009b007a003d0000
  0x60000f00004ef60000e00004c27800025fb00007800024f9c0007800023f9800078000f000045b1129a0003400010bda000087e20f3000013fc4de12a0487119840160000c0001800007ce1eb300000f3d4000380000ebdc000073ca00003be0e35400030000600001b386acc000034f58000e000032f7000018f2c0000cf830d5800060000e00005ce168180000b3da000340000abd8000053cc00002be0a15a00007fc1bd85f413c24000300007000025709198000047ed0001c000043ee000020e68000e00001ef700000ef3400008b81f70719a0002800006ad4000033ed000018e680000beb000006f41684800070001e000027e7000180003000004601016000007f9c000053c1260380e00001bc60000e000017ed00000ae6800004e9800060000c00000780185800000be6000004e3800001e9c00003340870080c00004da0ae00328

theorem cut103 (cfg : Conditions G) : Excluded G roots 104 :=
  advance (lo := 103) cfg (cut102 cfg) part103 (by decide +kernel)

def part104 := unpack 0x1314130112ee12cd12ba128b1278126512441231121e11fd11c011ad118c117911661145110810f510e210b310a0107f106c104b100e0ffb0fe80fd50f980f850f720f430f140e910e7e0e6b0e4a0e290dfa0de70dd40db30d840d710d5e0d3d0d0e0cfb0ce80cc70cb40c930c560c0b0bf80be50bc40ba30b900b6f0b5c0b490b360af90ae60ac50a960a4b0a380a250a0409e309d009af099c0989097609390926090508d6088b0878086508440823081007fd07ce07bb07a80787075807290716070306d406b3066806550642062f061c05fb05e805c7056e055b053a0527050604f304e004bf04ac048b044e043b0428040703d8037f036c035903460333031202ff02de028502720251023e021d020a01f701d601c301a201650152013f011e00ef009600210000
  0xa000140002c00024a160002c000247c90b50000a0001600011b870000c0003c00022ade000119645c9130a0001600010f860000e0003c000212de00010d642c9070a0001800030000205c80660000b00007e578000b00007cf580003fd8fb23dc28000300007000160000f2e3c30ee6f0001e0002c0001d64743580003b78e70a000094f24ec8f923a088720987a31c8540003c0003000037b980001b89e0000e043683c00078000600006af3000035f8d2070001e0001c00019bce0000cfe3281800050000f000062f50000b000060f5800031f8c362f8a80001b3c68719185e260000a0001e0000b78f00005af50000b000058f5000060000e00030000159c556150d60003c00014bd60000a7e28c28000173c59b15e050150000b0001e00009b8f00004cf58000a00004af5800060000e00030000121c476118d40003c000113d400008be21c2c00013bc4ba126042158000c0001e00007e0f00003ef60000d0001c000079c1da3400030000f000038f300001cf86ee600003af0da5800034000700001a70662d000032f6000020787b21a90622c0000c0001800030000f00002c478000f00002a47800017f05da16e056e148180005000013fa80005800012fac000600006000022f600006000020f6000011f843c0feb000060000600001cf300000ef8362c000028f09ac24a07981a53800070000e0001c000780000aa3c0007800009a3c000063817d05b01460480e00028000043d40002c00003bd6000300003800005fb00003800004fb0000033c0ae02358000300003800002f9c00001bc0416000008f81f606d00ee01a980001c7c5dc13ec41a0c2019700992000003c8

theorem cut104 (cfg : Conditions G) : Excluded G roots 105 :=
  advance (lo := 104) cfg (cut103 cfg) part104 (by decide +kernel)

def part105 := unpack 0xa2f0a1c09fb09e809c709a609930972095f093e092b091808e908d608b50886081f080c07f907ca07a90796077507540725071206ff06d006af069c067b065a062b0618060505d605b505a205810560053104e604d304c004910470045d043c041b040803e703c60389037603550334031302f202c302b0029d027c026902560227020601c901a80195017401530132011f010c00dd00bc009b007a003d0000
  0x60000f00004ef60000e00004c27800025fb00007800024f9c0007800023f9800078000f000045b1129a0003400010bda000087e20f3000013fc4de12a4487119840160000c0001800007ce1eb300000f3d4000380000ebdc000073ca00003be0e35400030000600001b386acc000034f58000e000032f7000018f2c0000cf830d5800060000e00005ce168180000b3da000340000abd8000053cc00002be0a15a00007fc1bd85f413ca0000300007000025709198000047ed0001c000043ee000020e68000e00001ef700000ef3400008b81f70719a0002800006ad4000033ed000018e680000beb000006f41694000070001e000027e7000180003000004641016000007f9c000053c1260380e00001bc60000e000017ed00000ae6800004e9800060000c00000790185800000be6000004e3800001e9c00003340870080c00004da0ae00309

theorem cut105 (cfg : Conditions G) : Excluded G roots 106 :=
  advance (lo := 105) cfg (cut104 cfg) part105 (by decide +kernel)

def part106 := unpack 0x15451532151f14fe14eb14ae148d147a14671446143313f613d513c213af138e137b133e132b131812f712e412c3128612731260123f122c120b11ce1191117e116b114a113710fa10e710d410b310a0107f1042102f101c0ffb0fe80fc70f8a0f4d0f3a0f190f060ef30ee00ebf0eac0e8b0e320e1f0e0c0ddd0dca0da90d7a0d670d540d250d120cf10cc20caf0c9c0c6d0c5a0c390c0a0bf70be40bb50ba20b810b520af90ae60ac50ab20a9f0a8c0a6b0a580a3709de09cb09b809890976095509260913090008d108be089d086e085b08480819080607e507b607a307900761074e072d06fe06a50692067f065e064b062a0617060405f105b405930580056d055a051d04fc04e904d604a7049404730460043f0402039b03880375035403410320030d02fa02e702aa0289027602630250021301f201df01cc019d018a01690156013500f800910000
  0xe0003c0006000051a3c000600005221446508bc000283ce0003c000680004ea3c000680004f213864d8bc00026bce0003c000500004babc000500004c292c64a8bc00050000f000092f50000c000090f6000049f92384792800050000f00008cf50000d00008af6800046f917a44928000253c8ed2230e0003c0005800042abc000580004329086418bc00058000f000080f58000c00007ef6000040f8ff83e92c00058000f00007af58000d000078f680003df8f3a3b92c00020bc7cd1db0e000200001d05e00038000400008000070478000800006e57800039f8e5c38c0dea36a2400060000c00006bb1aa98000300001a3d00000d3e33a2400068000d000065b1929a0003400018bd00000c7e30a2400050000a00005fd17b1400028000173d00000bbe2daa400058000b000059d163160002c00015bd00000afe2aaa40001b3c66d18305ab1528e000240001485e0003800048000900004e478000900004c57800028f8a1c27c89aa25a2000060000c000049b122980003000011bd200008fe22a2000068000d000043b10a9a00034000103d2000083e1fa2000050000a00003dd0f314000280000ebd2000077e1caa000058000b000037d0db160002c0000d3d200006be19aa000012bc44d0fb038b0ca8e000380007800017fb80007800016fb800060000d0001a000057a1538522c000028f70000c0001a0003400009b425709058000047ee0001e0003c000085820578000c00001ef60000d00001cf680000ff83ba0de380000c3c2ed0b3027908a01a570000e0001e00002fee0001e00002bee000140002c0005800009d824e088a8000043dc0002800058000b00000eb035c0c15000005fb800078000f00000960211e0002800001bd40002c000013d600000fe02d8074e000018f05ac14a03e40a80091c00014be4fe933843d8eb429c86300ca80287

theorem cut106 (cfg : Conditions G) : Excluded G roots 107 :=
  advance (lo := 106) cfg (cut105 cfg) part106 (by decide +kernel)

def part107 := unpack 0x5ac05990578056505440531051e050b04ce04ad049a0487047404370416040303f003c103ae038d037a0359031c02b502a2028f0260024d022c01fd01ea01c901a80179016601530124011100f000c100ae008d006c003d0000
  0xe0001e000057ee0001e000053ee000140002c0005800013d84cc128a8000093dc0002800058000b000022b0858201500000ffb800078000f00001d70711e0002800006bd40002c000063d6000037e0cd82f4e00002cf0aac28a08e41e80591c00028000500000a20264e0001c000023ee000012f042960003800003bdc00001bca00000fe0328c0002c000580000520124e0001c00000fee000008f01ad400038000013dc000007ca000005e00acc00002bc05d80347

theorem cut107 (cfg : Conditions G) : Excluded G roots 108 :=
  advance (lo := 107) cfg (cut106 cfg) part107 (by decide +kernel)

def part108 := unpack 0x5ac05990578056505440531051e050b04ce04ad049a0487047404370416040303f003c103ae038d037a0359031c02b502a2028f0260024d022c01fd01ea01c901a80179016601530124011100f000c100ae008d006c003d0000
  0xe0001e000057ee0001e000053ee00018000340006800013e84cc128b0000093dc0003000068000d000022d0858201600000ffb800078000f00001d70715e0003000006bd800034000063da000037e0ce82f8e00002cf0ab428c08e41e80595c00030000600000a28264e0001c000023ee000012f0431a0003800003bdc00001bcc00000fe0330c00034000680000528124e0001c00000fee000008f01b5800038000013dc000007cc000005e00b4c00002bc05e80387

theorem cut108 (cfg : Conditions G) : Excluded G roots 109 :=
  advance (lo := 108) cfg (cut107 cfg) part108 (by decide +kernel)

def part109 := unpack 0xa0e09fb09e809b909980985097209430922090f08fc08cd08ba08990886086508280815080207d307c0079f078c076b072e071b070806f506e206b3067606630642062f060e05df05cc05ab059805770548050b04f804e504c404b104740461044e043b042803dd03ca03a9037a036703540341032e02e302d002af0280026d024c02390226020501d601a7019401730160014d012c00fd00ce00750000
  0x3800078000700004d11301e000097ee0001e0001c00012444807800023fb800078000700004531101e0003c00010bce0003c000103ce000087e20c87f0e0001e0001c0000f4c3c078000f00003af38000f000038f380001df87321bc3800078000f00012000200000ce4328780001ac8690189bc0007800017c380007800016fa00000bbc2c848000f00002a970000f000028f4800014f84f28000030f0ae426838000f0000e000046cf0001e000048c1118422f000100002000058000a00001fd07b01db072900002000006bd0000037e0cb24000480009000160002800005f416c056c14a480009000012f4800009f822c80001e00001e2f000140003c000033d400001be05da800003bc0a438000f000008178000a0001e00000bea000006f012d400000fe01a9c000083c18904200950091c00009de25488d01f286c81298022e

theorem cut109 (cfg : Conditions G) : Excluded G roots 110 :=
  advance (lo := 109) cfg (cut108 cfg) part109 (by decide +kernel)

def part110 := unpack 0xb160b030af00add0abc0aa90a880a590a460a250a1209f109de09cb09b8097b0968094709340913090008df08b0082d080c07f907e607d307c0079f078c07330720070d06de06cb06aa067b064c063906260613060005df05cc05730560054d051e050b04ea04bb048c0479046604450432041103d403c103a00371035e034b032a031702f602b902a602930280026d025a022b01e001cd01ac017d016a01570136012300e600d300b200830000
  0x1c000400008000180000a789000180000a3a9000052d14310000240001385600024000130540003400060000900004ad127048940000e000046250000c000044c68000d000042d6000021e88388000055d15304f9135c4b611d44541001000007fe70001e0003c00078000800003a878000a00003d90f203b40e4838178000f0001e00006d01a83c0007000019fa00000d3c321580001bf863670001e0003c00078000800002c978000a00002f90ba02d40ac82a178000f0001e00005121383c0007000012fa400009bc2415800014f847670001c0002c0000815c0003c000079d6000042a0f983a2e0001e000037ea00001cf06ace0002c000700000bfb8000700000afb8000063c167050960003800070000e000160002c00003f80e758000095823408281a4e0001e000017eb00000cf02ace000380005800003ab80005800004280c6028b80007000001fb8000013c02b380002b787d618484500cb026a04a00207

theorem cut110 (cfg : Conditions G) : Excluded G roots 111 :=
  advance (lo := 110) cfg (cut109 cfg) part110 (by decide +kernel)

def part111 := unpack 0xb160b030af00add0abc0aa90a880a590a460a250a1209f109de09cb09b8097b0968094709340913090008df08b0082d080c07f907e607d307c0079f078c07330720070d06de06cb06aa067b064c063906260613060005df05cc05730560054d051e050b04ea04bb048c0479046604450432041103d403c103a00371035e034b032a031702f602b902a602930280026d025a022b01e001cd01ac017d016a01570136012300e600d300b200830000
  0x1c000400008000180000a789000180000a3a9000052d14310000240001385400024000130560003400060000900004ad127048940000e000046250000c000044c68000d000042d6000021e88388000055d15304f9135c4b611d44541001000007fe70001e0003c00078000800003a878000b00003d90f203b40e4838178000f0001e00006d01a83c0007000019fa00000d3c321500001bf863470001e0003c00078000800002c978000b00002f90ba02d40ac82a178000f0001e00005121383c0007000012fa400009bc2415000014f847470001c000280000815c0003c000079d4000042a0f983a2e0001e000037ea00001cf06a8e00028000700000bfb8000700000afb8000063c167050940003800070000e000140002800003f80e750000095823408281a4e0001e000017ea00000cf02a8e000380005000003ab80005000004280c6028b80007000001fb8000013c02a380002b787d418484500cb026a04a00207

theorem cut111 (cfg : Conditions G) : Excluded G roots 112 :=
  advance (lo := 111) cfg (cut110 cfg) part111 (by decide +kernel)

def part112 := unpack 0x5ee05db05c805a70594057305440531051004fd04ea04d7049a0487046604530432041f03fe03eb03ca039b0318030502f202df02be02ab028a025b024802270214020101ee01b1019e017d016a014901360115010200e100b2002f0000
  0x2000040000e00002ce48000e00002af4800015f853c80001400004e2b0001e000380004800012f849c11ca00004800010934000480000f92c000700000ef3c000780000dfb8000073c1ae4000017785bc14484ce113040a0f2032080001000020000700000af240007000009fa4000053c12e40000a000010158000f0001c0002400003bc0de03250000240000289800024000020960003800001b9e0003c000013dc00000be01f2000005fc16e04640f702d809501d0020400000c680387

theorem cut112 (cfg : Conditions G) : Excluded G roots 113 :=
  advance (lo := 112) cfg (cut111 cfg) part112 (by decide +kernel)

def part113 := unpack 0x5ee05db05c805a70594057305440531051004fd04ea04d7049a0487046604530432041f03fe03eb03ca039b0318030502f202df02be02ab028a025b024802270214020101ee01b1019e017d016a014901360115010200e100b2002f0000
  0x2000040000e00002ce48000e00002af4800015f853c80001600004e2a0001e000380004800012f849c11ca00004800010934000480000f928000700000ef3c000780000dfb8000073c1ae4000017785bc14484ce113040a0f2032080001000020000700000af240007000009fa4000053c12e40000b000010150000f0001c0002400003bc0de03250000240000289800024000020940003800001b9e0003c000013dc00000be01f2000005fc16e04640f702d809501d0020400000c680387

theorem cut113 (cfg : Conditions G) : Excluded G roots 114 :=
  advance (lo := 113) cfg (cut112 cfg) part113 (by decide +kernel)

def part114 := unpack 0x17dd17ca17b517a0178d176c175917461733170416c716b416931680166d165a162b15ee15db15ba15a71594158115521515150214e114ce14bb14a81479143c13f113de13cb13aa1397138413551318130512f212d112be12ab127c123f122c121911f811e511d211a3116611531140111f110c10f910ca108d1042102f101c10090ff60fab0f980f850f720f5f0f140f010eee0edb0ec80e7d0e6a0e570e440e310de60dd30dc00dad0d8c0d4f0d3c0d290d160cf50cb80c510c3e0c2b0c180be90bc80bb50ba20b730b520b3f0b2c0b190af80abb0aa80a950a660a530a320a1f0a0c09dd09ca098d097a09670938091708a2088f087c0869083a0819080607f307c407a30790077d076a0749070c06f906e606b706a406830670065d062e061b05de05cb05b80589056804f304e004cd04ba049904780465045203f903e603d303c0039f037e036b035802ff02ec02d902c602a502840271025e020501f201df01cc01ab018a01770164010b00c000210000
  0xe0001c01c3e00e3f0001000016ac8000100003800078000597963c80000b492ce0b016800080000ae64000080001c0003c0002afcaae4000056c9590548b00004000053b2000040000e0001e000149e51f2000029a4a582885600020000281900002000070000f00009df2739000013f24f41362a0000afd2a30a1b26a8e00020000480004bb2400070000f000095f2539200013124b41262d000100002400024192000380007800047791bc9000091923e08c160000800012000112c90001c0003c00021fc86e480004549110428ac000400009000082648000e0001e000101e3ff2400020e48181f854000125a45e10963ed1c00060000c00018000300001eec7aa1e5878260000d0001a00034000680003b58eb43a30e64d000140002800050000a000071d1c306f61b8940002c00058000b000160000d9a35e0d4c3492c00070000e0001e0000cb09000067f19a064370000e0001c0003c000182500000c5e30c8be6e000077d1cb06db1a2863917a0e0002800038000700005bd16b120000b36a0000e0001c00015f456c400002ada800058000b000140000a2cb000053a149850158000b0001600009ce2692c0005800025d1c00058000b000049a120560002c00012ac477119940002c000580002238864b0000426500002e58b122a409ee26308a4208a80006000070000e00007d61ed240000f3580001c000380001d587348000038d60000d0001a000300000d19a00006d81ab0662d0001a000340000c5c30268000d00002ec38000d0001a0000598158b40006800016e854e14b3000068000d00002770989a00004acc00003fd0ee43780c9c2f60a0824160000c00018000200000825000003f8d0001a0003000008b4216078c1d207058000340006800080000189400000beb000060000d00001ac0658163054814168000a00014000200000425000001f4b000160002800004ac116038c0d2030540002c00058000800000894000003da800050000b00000aa02580630148041580000de827805d807470000b9d2e30b7b2da89991f205d610142340080e000003e6

theorem cut114 (cfg : Conditions G) : Excluded G roots 115 :=
  advance (lo := 114) cfg (cut113 cfg) part114 (by decide +kernel)

def part115 := unpack 0x16d116be16ab168a165b163a1627161415e515c415b1159e158b154e153b1528150714d814c514a4146714541441142e13f113de13cb13aa137b13681347130a12f712e412c31294128112601231121e120b11ea11c911b611a311741153111610a1108e106d105a1047100a0fe90fd60fc30f940f810f6e0f4d0f1e0eef0ece0ebb0ea80e790e660e530e320e030dd40db30da00d8d0d5e0d4b0d2a0cfb0cda0c8f0c7c0c5b0c480c350bf80bd70bc40bb10b820b6f0b5c0b3b0b0c0add0abc0aa90a960a670a540a410a2009f109c209a1098e097b094c0939091808e908c8087d086a08490836082307e607c507b2079f0770075d074a072906fa06cb06aa0697068406550642062f060e05df05b0058f057c0569053a0527050604d704b6046b045804370424041103d403b303a0038d035e034b0338031702e802b902980285027202430230021d01fc01cd019e017d016a01570128011500f400c500a400590000
  0x1c0003c00038000578bc0002c04ae07800056fb80007800090000abf2a810000153ee0001e000240007800053c14c65283c00038000f0000a2f3800051f943070001200013fe80000a4f28249e870000f000120003c00027209b32681e0001c000780004bf9c000263c968380009000094f400004cf92b249c3800078000800009087800048c11e6f0001200011be800008ef2321c000200007800044bbc000223d0000240003800043790b2e000084f4000045790f2418200002c7cac92a209d524908b22085c0001c0002020e00020000400003fc8fd03e8b40001f3d80003c000780003d38f22f0000e0003c0001dbce0000efe3ac1c0001e3c74d4800039f3000078000f00007171c05e0001c0007800036f9c0001bbc6c83800037f8d7a900006ae60000f0001e0000d103383c0007000032fa000019bc6416800031f1c0001ef872b1a686276000070000608380008000100000bf22f40ba2c00005cf68000f0001e0000b4e2c8bc00038000f000056f380002bf8ab07000058f153120000a7cd0001e0003c000145c5017800070001e00009be700004ef1320e00009fe25e2400012b9a0003c0007800024408e0f0001c00008be8000046f11058000087c700005be14ac49a109da0001c0001020e00020000400001fc87d01e8ac0000f3d40003c000780001d38722f0000e0003c0000dbce00006fe1ac1c0000e3c34b4800019f2800078000f00003170c05e0001c0007800016f9c0000bbc2c83800017f8576900002ae50000f0001e00005101383c0007000012fa000009bc2415800011f1c0000ef832d0a7022750000700002083800080001000003f20f403a2a00001cf58000f0001e000034e0c8bc00038000f000016f380000bf82b07000018f05292000027cb0001e0003c000045c1017800070001e00001be700000ef0320e00001fe05d2400002b960003c0007800004400e0f0001c00000be8000006f01054000007c700001be04b409c009d6000103c30e883810d80346

theorem cut115 (cfg : Conditions G) : Excluded G roots 116 :=
  advance (lo := 115) cfg (cut114 cfg) part115 (by decide +kernel)

def part116 := unpack 0x16d116be16ab167c165b16481635161415e515c415b1159e158b154e153b151a150714f414d314a4146714541441142e13f113de13bd13aa139713761347130a12f712e412c31294128112601231121e120b11ea11c911b611a311741153111610a1108e107b105a1047100a0fe90fd60fc30f940f810f6e0f4d0f1e0eef0ece0ebb0ea80e790e660e530e320e030dd40db30da00d8d0d5e0d4b0d2a0cfb0cda0c8f0c7c0c690c480c350bf80bd70bc40bb10b820b6f0b5c0b3b0b0c0add0abc0aa90a960a670a540a410a2009f109c209a1098e097b094c0939091808e908c8087d086a08570836082307e607c507b2079f0770075d074a072906fa06cb06aa0697068406550642062f060e05df05b0058f057c0569053a0527050604d704b6046b045804450424041103d403b303a0038d035e034b0338031702e802b902980285027202430230021d01fc01cd019e017d016a01570128011500f400c500a400590000
  0x1c0003c0004000058795e090000aef70000f0000e0001562f0000ac12a81e000153ee0001e000200007800053c94c65283c0007800051fa000038000f0000a0f3800050f93f270000a4f28a49e870000f000100003c00027249b32681e0003c000263d00001c000780004af9c00025bc949380004cf92f249c3800078000800009097800048c91e6f0001200011be800008ef2325c000240007800044bbc000223d2000200003800043790b0e000084f4800045790f0418240002c7cad92a209d524908b22085c00020000380003fc9c000480004048fd03e8b40001f3d80003c000780003d38f22f0000e0003c0001dbce0000efe3ac9c0001e3c74d4000039f3000078000f00007171c05e0001c0007800036f9c0001bbc6c93800037f8d7a800006ae60000f0001e0000d123383c0007000032fa400019bc6416800031f1c0001ef872b1a686276000080000e0000bf27000120000c122f40ba2c00005cf68000f0001e0000b4e2c8bc00038000f000056f380002bf8ab27000058f153100000a7cd0001e0003c000145c5017800070001e00009be700004ef1324e00009fe25e2000012b9a0003c0007800024488e0f0001c00008be9000046f11058000087c700005be14ac49a109da00020000380001fc9c0004800020487d01e8ac0000f3d40003c000780001d38722f0000e0003c0000dbce00006fe1ac9c0000e3c34b4000019f2800078000f00003170c05e0001c0007800016f9c0000bbc2c93800017f8576800002ae50000f0001e00005121383c0007000012fa400009bc2415800011f1c0000ef832d0a702275000080000e00003f270001200004120f403a2a00001cf58000f0001e000034e0c8bc00038000f000016f380000bf82b27000018f05290000027cb0001e0003c000045c1017800070001e00001be700000ef0324e00001fe05d2000002b960003c0007800004480e0f0001c00000be9000006f01054000007c700001be04b409c009d6000103c30e883810d80346

theorem cut116 (cfg : Conditions G) : Excluded G roots 117 :=
  advance (lo := 116) cfg (cut115 cfg) part116 (by decide +kernel)

def part117 := unpack 0x164d163a1627161415f315d215bf15ac15531532151f14fe14dd14ca14b7149614751462144f142013ff13c213a1138e137b135a13391326131312e412c3128612651252123f121011fd11dc11ad119a11791158112910d010bd10aa1097107610551042102f0fd60fb50fa20f810f600f4d0f3a0f190ef80ee50ed20ea30e820e450e240e110dfe0ddd0dbc0da90d960d670d460d090ce80cd50cc20c930c800c5f0c300c1d0bfc0bdb0bac0b530b400b2d0b1a0af90ad80ac50ab20a590a380a250a0409e309d009bd099c097b096809550926090508c808a7089408810860083f082c081907ea07c9078c076b075807450716070306e206b306a0067f065e062f05d605c305b0059d057c055b0548053504dc04bb04a80487046604530440041f03fe03eb03d803a90388034b032a0317030402e302c202af029c026d024c020f01ee01db01c801990186016501360123010200e100b200590000
  0x1abe000300006000080000aa94000054e3400068000c0000acd2adca8329c8a616000052f9c0007000051fb800028b8e00030000780004f83c00027bd800038000700004e71370900009af6000050793ba4c8b00002638e00030000780004a83c000253d8000380007000049712328000090f600004b7927a478b000023b8e00030000600004629164e0001c000113ee00008af2231a0003800021bdc00010bcc000087e2130e000149c50e12f246c106a70001a00034000400003fca00001fb58000300006800040e100e3e98f843d8b40001ebce000380001e3dc0000efc70001a0003c0001d01e0000e7ed0001c000380001c787084800037fb40001d7c72c1b85a0000dbc70001a0003c0001a81e0000d3ed0001c0003800019f86694000032fb40001afc68c1905a0000c7c70001a00034000185460270000e00005ef700002ff8bbac0001c0000b7ee00005ae600002e70b3a7000079e1db46c918a058538000a0001400020000152500000a74b000160002800015ac557148c5121405400009fe70001c00009bee00004ce38000a0001e0000920f000048f50000e0001c00008dc22c24000113d4000095e23d8862a000042e38000a0001e00007e0f00003ef50000e0001c000079c1dca00000ebd4000081e1ed8722a000038e38000a0001400006c81a9380007000019fb80000d3c32a58000e000030f7000017f280000c782ea38000277097420c86f016a1c00058000b0001000005328000028b50000a00016000057415384e613104a2b000024f38000e000022f7000010f1c00058000f00001e0780000efac00070000e00001be06a12000033eb00001ff0728181580000bf1c00058000f00001407800009fac00070000e000011e0425000001feb000015f04a80e15800006f1c00058000b00000b40289c00038000023dc000013e03da80007000002fb80000139400000dc01d9c00008f820b05a40c80090e00015bc4168af816580346

theorem cut117 (cfg : Conditions G) : Excluded G roots 118 :=
  advance (lo := 117) cfg (cut116 cfg) part117 (by decide +kernel)

def part118 := unpack 0x15aa15971584155515341521150e14df14be14ab14981469145614431430140f13d213bf139e138b13781365133612f912e612d312a41283120e11ed11da11c711b411a1118e115f1114110110e010b11090107d106a10571044103110020fb70fa40f830f540f330f200f0d0efa0ed90eb80ea50e920e630e180df70de40dd10db00d810d600d4d0d2c0d190cf80cc90ca80c6b0c580c450c320c110bf00bdd0bca0b9b0b500b2f0b1c0b090ae80ab90a980a850a640a510a300a0109e009a30990097d095c09490936090708f408e108c0089108620825081207f107de07bd079c077b074c07390718070506e406c306a2067306360623061005fd05ea05d705b605a30582051b050804f504d404a50492047f045e042f041c040903e803b9036e035b0348031902f802d702c402b1028202610240022d021a01eb01ca01b70196017501620141012000e3009800830000
  0x280003000060000a7d29b1200014b6a0000c0001800028f4a2c4000050da800058000b00009f6278960002c00058000a00009a7580004e5136e4c8ac000580004bd1800058000b000160001294498ac00025ac957249940002c0005800048311e4b00008e750000545949250413ae4c31224468a8000233ce0003800070000e000180003000021f886660000456913844210a4e0001e000107ec000084f20b0c000103c70001c0003800070000d0001a0000f9c3db340001ff47ec1f507a270000f000078f680003cf8efa6000076e3800060000c000300001cb580000e22b00010000240001be46e8580003a68e783830da8700006cf50000f0001c0000d3ee00006af1a18e0000cfca000160000cac70001e0000c7eb000064f189cc0000c3ca00006be19986025000060000c00030000173580000b62a00010000240001664588500002f68bb82d30ae87000056f58000f0001c0000a7ee000054f1498e0000a3cb0001400009ec70001e00009bea00004ef131cc000097cb000055e14184a258000e0001e00008fee0001e0003c000115c44178000a0001e000083ea000042f102d4000087e1fa38000123c4640f85c000380000f3dc000300000eb58000073ea000038e500001df06e2b0001c00006bee00018000067ac000032f5800018f2c0000d38301500001ef06d617d1c00050000a00014000280007000014fac0007000013fa80000b7c2cb0ae42a80a1c26150000c0001e000047ec000024f08b9800034000780000ffb4000083c1ee68000e0001e000037ee00001cf0691c00004be10e83b80cb98000400009000017905a1600002bea000014e50000800012000025208c28000043d600001fcb000120002400003600c04800005fa00007000004fb8000023900002000001bd200000bc900000ae01e4040400000c70276075006c7006cf800045f101a3ae0bf624d05cc01200207

theorem cut118 (cfg : Conditions G) : Excluded G roots 119 :=
  advance (lo := 118) cfg (cut117 cfg) part118 (by decide +kernel)

def part119 := unpack 0x14a2148f147c144d142c1419140613d713b613a313901361134e133b1328130712ca12b7129612831270125d122e11f111de11cb119c117b110610e510d210bf109e108b106a102d100c0ff90fe60fc50fb20f910f540f330f200f0d0efa0ee70ed40ea50e5a0e470e260e130df20ddf0dcc0d9d0d8a0d690d3a0cef0cdc0cbb0c9a0c6b0c580c450c320c1f0c0c0bdd0b920b7f0b5e0b4b0b2a0b170b040ad50ac20aa10a720a270a1409f309d209a30990097d095c09490936090708f408e108c0089108620825081207f107de07bd079c077b074c07390718070506e406c306a2067306360623061005fd05ea05d705b605a30582051b050804f504d404a50492047f045e042f041c040903e803b9036e035b0348031902f802d702c402b1028202610240022d021a01eb01ca01b70196017501620141012000e3009800830000
  0x3000030000600009fb27a9200013bac0000c0001800026ec9aa400004ceb000068000d00009762589a0003400068000c0000927680004a6126e488b40006800047e1800068000d0001a0001198458b400023b48d722998000340006800044310e4d00008676000050693924c412ae4831124428b0000213ce000300007000040fb8000700003ffb800020bc8061f8980000fbc70001a000380001ebdc000380001e3dc0000f7e3cb0ee4d000076e38000f0001e0003c00050000a000071f1c1940000e9639d0e4a3793c0006000036fb00006800035fb400050000a00006941a09c0003800019bdc0000cfe32d2c0001bbc6cd1ab064038000e000062f7000030f2800018f860a30000f0001e0003c00058000b00005bf169960000bd62ed0b8a2c93c000600002bfb0000680002afb400058000b00005341489c00038000143dc0000a3e27da8000163c56d15304e038000e00004cf7000025f2c00013784ab30000e0001e00008fee0001e0003c000115c44178000a0001e000083ea000042f102d4000087e1fab8000123c4650f85c000380000f3dc000280000ead4000073ec000038e600001df06e2d0001c00006bee000140000676a000032f6800018f340000d38301600001ef06da17e1c00050000a00014000280007800014f2c0007800013f280000b782cb0ae42a80a1826150000a0001e000047ea000024f08b940002c000780000ffac000083c1ee58000e0001e000037ee00001cf0695c00004be10d83b40cb98000400009000017905a1a00002bec000014e60000800012000025208c30000043da00001fcd000120002400003600c04800005fa00007000004fb8000023900002000001bd200000bc900000ae01e4040400000c7027a076006c7006bf800041f0f9a3ae0bf624d05cc01280207

theorem cut119 (cfg : Conditions G) : Excluded G roots 120 :=
  advance (lo := 119) cfg (cut118 cfg) part119 (by decide +kernel)

def part120 := unpack 0x147f146c145914461433141213d513b413a1138e137b135a131d12fc12e912c812b512a2128f1252123111d811c511a411831170114f113c111b10fa10d910aa106d105a10471034102110000fc30fa20f8f0f7c0f690f480f0b0eea0ed70eb60ea30e900e7d0e400e1f0dc60db30d920d710d5e0d3d0d2a0d090ce80cc70c980c5b0c480c350c220c0f0bee0bb10b900b7d0b6a0b570b360af90ad80ac50aa40a910a7e0a6b0a2e0a0d09b409a10980095f094c092b091808f708d608b50886084908360823081007fd07dc079f077e076b07580745072406e706c606b30692067f066c0659061c05fb05a2058f056e054d053a0519050604e504c404a3047404370424041103f003dd03bc03a903880359031c030902f602c702a60285025602430230020f01fc01db01c801a70178013b0128011500e600c500a400750000
  0x6df8000c0001c00038000700004d8b800027649c82685a000133ec0001c00038000700004a8b800025e49682505a000127ec0001e000123ec00010000240007000047c91d0468b4000233d800013de4c592544839164c0001c000113ee000088e60000e000086f70000a000084b5000041fb000020b9800010bc408b400022b887c2010e0003400070000e0001c0000f62e00007d91f207a1600003cfb400070000e0001c0000ea2e00007791da07416000039fb40007800038fb40004000090001c0000df23740da2c00006cf680003f78f163950e0e359340007000034fb80001a3980003800019bdc00028000192d40000c7ed000062e6800032f0c22c00006ae19f460438000a0001c00038000700002d8b800017645c8168560000b3ea0001c00038000700002a8b800015e4568150560000a7ea0001e0000a3ea00010000240007000027c89d0268ac000133d40000bde2c68a582838964a0001c000093ee000048e50000e000046f70000c000044d6000021fa800010b9400008bc208ac00012b847a1014e0002c00070000e0001c0000762e00003d90f203a1500001cfac00070000e0001c00006a2e00003790da03415000019fac0007800018fac0004000090001c00005f217405a2a00002cf580001f7871a196060e1592c0007000014fb80000a3940003800009bdc0003000009358000047eb000022e5800012f0422a00002ae09ec20538000e0001e00003bee0001e000037090001e000033e800001af0621c00003de0e402e6e0001e0003c000055c1437000009fa400004b9000002dc08c1c00070000f00000ef70000f00000c940000f00000af4000005f8132e00000ff036408370000f0001e00000cc029b8000013d2000007c8000007e00a4e00013fc3fe8bf81fd83f408480306

theorem cut120 (cfg : Conditions G) : Excluded G roots 121 :=
  advance (lo := 120) cfg (cut119 cfg) part120 (by decide +kernel)

def part121 := unpack 0x10e310d010bd10aa1089107610551026101310000fed0fb00f9d0f7c0f690f480f350f140f010ee00ecd0eac0e7d0dfa0dd90dc60db30d840d710d500d2f0d1c0cfb0cda0c9d0c7c0c690c560c270c140bf30bd20bbf0b9e0b7d0b400b1f0b0c0af90ad80aa90a880a750a540a330a2009ff09de09cb09b8099709840963092609050890087d086a085708360823080207d307c007ad079a075d074a0729071606f506e206c106ae068d067a0659062a05a70586057305600531051e04fd04dc04c904a80487044a04290416040303d403c103a0037f036c034b032a02ed02cc02b902a60285025602350222020101e001cd01ac018b0178016501440131011000d300b2003d0000
  0x6ff80008000100003800020392000380001fbd20000ffe3ef2000078000e000120000f7e3d70f328000140000ee2b000120000ea4d000120000e64b0001c0000e3cf0001e0000dfee000070f1bb90000105e40f0f923c38ecc3a28e48368200001b3ce0003c000780003538d26f0001e0000ce0f000066f70000f00006427800031fa00001a3c65e18a120000c3c70001e0003c00017dc5e378000f00005c0780002dfb8000780002c93c000163d20000bbe2d70af28000056e38000a0001e0000a7ea000054f14b140000a3c70000e00009fea00004ee50000700004cf6000025f3000050000f000048f50000c000046f6000024f88f8229280001138e0000d7c3048ab028309aa252086070001000020000700001ff24000700001efa40000fbc3ce40000f0001c000240000ebc39e0e250000280000d856000240000d098000240000c896000380000c39e0003c0000bbdc00005fe16f20000107c40e0ee43770d583350c502c04000015f9c00078000f00002970a0de0003c0000981e00004bee0001e0000464f000022f4000013f849c10c240000838e0003c000780000f383a6f0001e0000360f00001af70000f0000182780000bfa4000073c19e05a5000002bc7000140003c00004bd4000027e08ea80000438e0001c00003bd400001bca0000e000017ed00000ae68000a0001e00000fea0001a00000bed000008f01b40425000001f1c0000ab81f905200f603140940080e000107c21680386

theorem cut121 (cfg : Conditions G) : Excluded G roots 122 :=
  advance (lo := 121) cfg (cut120 cfg) part121 (by decide +kernel)

def part122 := unpack 0x10e310d010bd10aa1089107610551026101310000fed0fb00f9d0f7c0f690f480f350f140f010ee00ecd0eac0e7d0dfa0dd90dc60db30d840d710d500d2f0d1c0cfb0cda0c9d0c7c0c690c560c270c140bf30bd20bbf0b9e0b7d0b400b1f0b0c0af90ad80aa90a880a750a540a330a2009ff09de09cb09b8099709840963092609050890087d086a085708360823080207d307c007ad079a075d074a0729071606f506e206c106ae068d067a0659062a05a70586057305600531051e04fd04dc04c904a80487044a04290416040303d403c103a0037f036c034b032a02ed02cc02b902a60285025602350222020101e001cd01ac018b0178016501440131011000d300b2003d0000
  0x6ef80008000100003800020392000380001fbd20000ffe3ef2000078000e000120000f7e3d70f328000160000ee2a000120000ea4d000120000e64a0001c0000e3cf0001e0000dfee000070f1bb90000105e40f0f923c38ecc3a28e48368200001b3ce0003c000780003538d26f0001e0000ce0f000066f70000f00006427800031fa00001a3c65e18a120000c3c70001e0003c00017dc5e378000f00005c0780002dfb8000780002c93c000163d20000bbe2d70af28000056e38000b0001e0000a7eb000054f14b160000a3c70000e00009feb00004ee58000700004cf6000025f3000058000f000048f58000c000046f6000024f88f82292c0001138e0000d7c3048ab028309aa252086070001000020000700001ff24000700001efa40000fbc3ce40000f0001c000240000ebc39e0e2500002c0000d854000240000d098000240000c894000380000c39e0003c0000bbdc00005fe16f20000107c40e0ee43770d583350c502c04000015f9c00078000f00002970a0de0003c0000981e00004bee0001e0000464f000022f4000013f849c10c240000838e0003c000780000f383a6f0001e0000360f00001af70000f0000182780000bfa4000073c19e05a5000002bc7000160003c00004bd6000027e08eac0000438e0001c00003bd600001bcb0000e000017ed00000ae68000b0001e00000feb0001a00000bed000008f01b40425800001f1c0000ab81f905200f603140940080e000107c21680386

theorem cut122 (cfg : Conditions G) : Excluded G roots 123 :=
  advance (lo := 122) cfg (cut121 cfg) part122 (by decide +kernel)

def part123 := unpack 0x180a17f717e417d117be179d178a1769173a1727170616f316d216bf169e168b167816651628161515f415e115c01591150e14ed14da14c714b414a11480146d1414140113ee13bf13ac138b135c132d131a130712f412e112c012ad12541241122e11ff11ec11cb119c116d115a11471126111310f210b510a210811052103f102c101910060ff30fc40f790f660f450f160f030ef00ecf0ebc0e9b0e5e0e4b0e380e170e040dc70db40d930d640ce10cc00cad0c9a0c870c740c530c400c1f0bf00bdd0bbc0ba90b880b750b540b410b2e0b1b0ade0acb0aaa0a970a760a4709c409a30990097d096a09570936092308ca08b708a4087508620841081207e307d007bd07aa079707760763070a06f706e406b506a2068106520623061005fd05dc05c905a8056b05580537050804f504e204cf04bc04a9047a042f041c03fb03cc03b903a60385037203510314030102ee02cd02ba027d026a0249021a019701760161014c01370122010d00f800e300ce00210000
  0x397c00038000800010000280002da92000280002d2d200016b659d2000048000588b000048000578b4000700005693000058000a000120001576555153280001400014f4b0001600014b6a0000a6b2929000017165bd165258395cc56295085182000028bce0003c00078000f0001000013b0f0001a00014124fc13ca4e11362f0001e0003c000266098078000e000096f400004bf92a2c00009af2530e0003c00078000f0001000011f2f0001a000125248c120a47111a2f0001e0003c00022e48a078000e000088f4800044f90e2c00008cf21b0e000380006000041a380007800040bb000021108232005c0003c0001fbd80000ffe3ee1c00070000e0001c00030000600003c70eeec00007bd1eb07941d89c0003c0001d3d80000ebe39e1c00060000e000070f70000e00006ef7000038f8dee3693000070000c00006a470000c00006b41a4c68170000e000066f7000033f8cb870000b9f287093921607c61c946c41900e0000c7c60000e0002000040000a00005ea48000a00005cb480002ed8b748000120000b22d000120000ae2c0001c0000aa4c00016000280004800029d8a5428ca00005000027d2c0005800026da800013ac4ca400003058bf42d48b0e2b30a8a2820960800004af38000f0001e0003c0004000022c3c0006000024488f02328884218bc00078000f00004181001e000380000fbd000007fe1e8b400010bc3cd38000f0001e0003c000400001bcbc000600001d487301c286c41a8bc00078000f00003390c81e000380000c3d2000063e178b40000d3c2ed38000e0001a0000568e0001e000052ed00002c40a8c28170000f000026f6000013f84ba70001c0003800070000d0001a000041c0fbb400008f422c08501e270000f00001cf680000ef837a70001a00038000063dc0003800005bdc000033e0bb82a4d0001c000340000491c0003400004d01130405c0003800003bdc00001fe06e9c000187c49d0ee42d809181a505100c03800005f1801e7e00f5f0073f803a7c01e3e00edf0077f803afc0002eb862d02b009b022807901a005701140340080c000003a5

theorem cut123 (cfg : Conditions G) : Excluded G roots 124 :=
  advance (lo := 123) cfg (cut122 cfg) part123 (by decide +kernel)

def part124 := unpack 0x15261513150014ed14cc148f146e145b143a1419140613e513c413b11390136f135c133b131a12eb12a0127f126c12591246122511e811c711b411931172115f113e111d110a10e910c810b51094107310440ff90fd80fc50fb20f9f0f8c0f790f660f530f160f030ee20e7b0e5a0e470e260e050df20ddf0dbe0d8f0d6e0d5b0d480d270d140cf30cb60ca30c820c610c320be70bc60bb30ba00b8d0b7a0b670b540b410b040af10ad00a690a480a350a1409f309e009cd09ac097d095c094909360915090208e108a408910870084f082007d507b4079f078c0779076607530740072d071a06dd06ca06a90642062f060e05fb05da05c705b405930580055f0522050f04fc04db04c804a7046a041103f003dd03ca039b037a03670346032502f602d502c202af029c025f023e022b020a01e901d601b5019401810160013f00f400d3009600210000
  0x2bfc00068000d000160001434d0000a3b28a8a05680004ffa8000700004efb8000273940002800026bda000133cd0001600012faa000096f68000e000094f7000049f34000257892a680004f7137a4c59222a000090d60000d0001a00028000232da00011d646d116ad00008af58000e000088f7000043f2c0005800042fb40002139a0002800020b56000103ed0001c0000ffee00007ee680004070fb6d000089e21b483a1f0560000f7ac000140002c00050000a0001a00034000480003ac8e9039ab4000580003892c0001e6c7891ddc7661c887015000037fa00007000036fb80001b390000340007000034fb80001abc6826800033f2000068000e000064f70000f000062f6800032f8c7030934000700002ffb800017b920000c1c2eea00001bb86bd19a45c0400002deb000050000b000140002800068000d000100000ab22a40a6ad000160000a24b000059b162057715985221405400009fe90001c00009bee00004ce48000d0001c000093ee00004af1209a00008fc90001a00038000113dc0003c00010bda00008be21c8824d0001c00007fee00003ee4000020707ba900004ee12f44680f012000077ac0058f8000a000140002800058000f0001e000180000d1c3360c95e0002c0000c0d600007161bc86d01ab0626178a80006800016fb40007000015fb800040000f000028f400006000026f4000014f84f21282000048000f000022f480006000020f4800011f84300f8240000bbc2ce0ab424907a1800003bc70001c0003c00006fc1a7700000cfb4000700000bfb800005b9a000031c0aab40000534e0002400040000c000012904601043000007fb40007000006fb80000339a0003c00002bd8000013cd0001e00000fec000006e68000077017804480b0d000004d380000e6826c0181c00029348fb1ea85a90ea03970099800000385

theorem cut124 (cfg : Conditions G) : Excluded G roots 125 :=
  advance (lo := 124) cfg (cut123 cfg) part124 (by decide +kernel)

def part125 := unpack 0x13bd13a813931380136d135a131d12fc12e912c812a7129412811252123f121e11ef11ce11bb11a81187117411531116110310e210c1109210471026101310000fd10fbe0f9d0f6e0f4d0f2c0f0b0ef80ee50eb60ea30e820e530e320e110df00ddd0dca0da90d880d750d620d330d120cd50cb40ca10c8e0c6d0c3e0c1d0bfc0be90bd60ba70b860b650b440b070af40ad30ab20a910a700a4109f609e309d009bd0980095f094c092b090a08f708e408b508a2088108520831081e080b07ea07d707b6077907660745072406f506aa06890676066306340621060005d105b0058f056e055b05480519050604e504b60495047404530440042d040c03eb03d803c50396037503380317030402f102d002a10280025f024c0239020a01e901c801a7016a01570136011500f400d300a400590000
  0x16fe00b9f005df80008000120001800025a49582518e000127eb0001c000123ee000090e58000f0001e00011da46e380007800045f9c000233c8a43000044f2c000400009000086f400009000084f4800043f90b2418200007000040fb80002038c000105c3fb1c00024b88fa22187e2580003eea800078000f00007be1eb5e000180001e3cc0000f3e3b92c0001db980000ebac000074c500008000120000e5238c1c0007800037f9c0001c3c6e43000036f300001b3580000d78a000120003c0001a19e0000cfe9000180003000019686465800031fa40001a7c668188120000c3c80001a0003c00017bda0000bfe2eb34000173920000b7a800018000300001668586580002bfa000015b920000aba9000060d16a454040000e000052f7000028f180001435600009f8b000053c1398e0000f9839d8d4c269280004000090000e0000972254092e6000048f58000e000046f7000022f2c00078000f000043d10b1c0003c000103cc000083e1fa1c0000fb9600020000480001dfa0000480001cfa40000f3c3a90e010000380000dbdc00006bc7000037e0d1cc00008fc22507ae1992c0000cb540003c0007800018705faf0000e00005be700002ef0b096000057cc00002ad6000014e28000400009000027909a0c0003c000093cc00004be11a1c00008b98000043ac000020c5000090001e00003aef00001cf48000c0001800003540cbac000063d200003de0dc02e09000016e40000d0001e000027ed000014f049da000023c9000010d40000c0001800001d406bac000033d0000017c900000ad480000ae81f2048200007000003fb800001b8e00000bab000004c58000046006e6000031c0a2c1f70089400013384c492f0263802c5

theorem cut125 (cfg : Conditions G) : Excluded G roots 126 :=
  advance (lo := 125) cfg (cut124 cfg) part125 (by decide +kernel)

def part126 := unpack 0x1316130312f012cf12ae129b127a126712541241120411f111d011a1115611351114110110ee10db109e107d106a1049102810150ff40fd30f960f830f620f410f200ef10ede0ecb0eb80e7b0e5a0e470e260e050df20dd10db00d730d600d3f0d1e0cfd0cce0cbb0ca80c870c660c530c160bf50be20bc10ba00b8d0b7a0b590b460b250ae80ad50ab40a930a720a430a0609f309e009bf0990096f095c093b091a08f908ca08b708a4088308540833082007ff07de07bd078e0751073c07290716070306f006cf06ae069b06420621060e05ed05cc05b905a6058505640551053e050f04ee04b10490047d046a044904280415040203d303b2037503540341032e02ff02ec02cb029c028902680247021801bf01ac0199017801650144010700e600c5009600210000
  0x347c00068000f000092e7800048fb40006000047fb40003000070001c00011ae4631162c0001e000113ec00008af2211a000127e48611c8439b400021b9200010ba80001a000240006800041e104a408b4000203d4000280001fbda0000fbcd000140000f7ed00007ae680003ff0f923c9a8000600003bfa40001db940000ebaa000078d1d3100003400048000d000072c1c547016800037fac0005800036fb40001b39a0002c0001abda0000d3cd00006ee1ae468358000c000066f4800032f2c000193560000cfa31e200006000060000607300002fcb00006000030c8bc42e8b0000173da0003800016bdc0000b3cd000180003800015bdc00038000153dc0000afe2ac8a62c000140000a36a000050f6000027f3000014b84e4680002df0b08268b400078000a00004af5000025f8922b000048e60000c000046f5800022f280001135400008fa2193000078000b000040f5800020f87e2a00003ee60000c00003cf500001df2c0000eb5600007ba1c930000133442b0e29000d3f000180003000048000600003273000018e24000600001ae869219c0604178b00000bbda000380000b3dc000057cd000180003c0000a01e00004fec0001c0003800009782463800011fb00000a7c26908858000043cd000180003c0000781e00003bec0001c0003800006f81a7300000cfb000007fc1c90605800002fcd0001800030000056014570000e000012f7000009f823890001c00001fee00000ee4800008701b8d00002de0ab020705980c568000d0001c000013ee0001c00000fee00000af02140636800002f3000001352000017a01e20000253484c1cec62a0de43640081000000385

theorem cut126 (cfg : Conditions G) : Excluded G roots 127 :=
  advance (lo := 126) cfg (cut125 cfg) part126 (by decide +kernel)

def part127 := unpack 0x1316130312f012cf12ae129b127a126712541241120411f111d011a1115611351114110110ee10db109e107d106a1049102810150ff40fd30f960f830f620f410f200ef10ede0ecb0eb80e7b0e5a0e470e260e050df20dd10db00d730d600d3f0d1e0cfd0cce0cbb0ca80c870c660c530c160bf50be20bc10ba00b8d0b7a0b590b460b250ae80ad50ab40a930a720a430a0609f309e009bf0990096f095c093b091a08f908ca08b708a4088308540833082007ff07de07bd078e0751073c07290716070306f006cf06ae069b06420621060e05ed05cc05b905a6058505640551053e050f04ee04b10490047d046a044904280415040203d303b2037503540341032e02ff02ec02cb029c028902680247021801bf01ac0199017801650144010700e600c5009600210000
  0x337c00068000f000092e7800048fb40006000047fb40003000070001c00011ae4631162c0001e000113ec00008af2211a000127e48611c8439b400021b9000010ba90001a000200006800041e104a408b4000203d4000280001fbda0000fbcd000140000f7ed00007ae680003ff0f903c9a8000600003bfa00001db940000ebaa000078d1d3120003400040000d000072c1c547016800037fac0005800036fb40001b39a0002c0001abda0000d3cd00006ee1ae068358000c000066f4000032f2c000193560000cfa31e240006000060000607300002fc300006000030c0bc42e8b0000173da0003800016bdc0000b3cd000180003800015bdc00038000153dc0000afe2ac0a62c000140000a36a000050f6000027f3000014b84e4680002df0b08268b400078000a00004af5000025f8922b000048e60000c000046f5800022f280001135400008fa2193000078000b000040f5800020f87e2a00003ee60000c00003cf500001df2c0000eb5600007ba1c930000133442b0e29200cff000180002000060000600003273000018e20000600001ae869219c0604178b00000bbda000380000b3dc000057cd000180003c0000a01e00004fec0001c0003800009782463800011fb00000a7c26808858000043cd000180003c0000781e00003bec0001c0003800006f81a7300000cfb000007fc1c80605800002fcd0001800030000056414570000e000012f7000009f823880001c00001fee00000ee4000008701b8d00002de0ab020705980c568000d0001c000013ee0001c00000fee00000af02140636800002f3000001350000017a01e24000253484c1cec62a0de03640081200000385

theorem cut127 (cfg : Conditions G) : Excluded G roots 128 :=
  advance (lo := 127) cfg (cut126 cfg) part127 (by decide +kernel)

def part128 := unpack 0xe510e3c0e290e160e030df00dcf0dbc0d9b0d420d210d0e0ced0ccc0cb90c980c770c640c430c220c0f0bfc0bcd0bac0b990b780b570b280b150af40ad30ac00a9f0a7e0a4f09e809d509c209a1098e096d0930090f08fc08db08ba0899088608650844082307e607d307c0079f078c076b072e070d06fa06d906b806970668062b0618060505d605b505a205810560054d052c050b04ce04ad049a0479045804370416040303e203c103a0037f0342032f031c02fb02e802c7028a026902560235021401f301e001bf019e017d0140012d010c00eb00ca00a9007a003d0000
  0x193e00cbf000120002400048000d00006a668000d00006866800036e0d9635d0d303382400019bcc00038000193dc0000c7c60001e0000c3eb000060e30000f00005ef500002ef1800068000d00005bb16a9a0000b3ec0001c0000afee000056e600002c70ab2c0001a0000a7a6000052f60000e000050f7000027f3000014784e96000032f0c5a2fd8b942a389a06000180002400012bd800024000123d8000097e24d88f4c000046e300009000044f6800021f3400010b4c00024000103da00007fcd00003ed3000022e88361ed1800030000900003af480009000038f480001df872e1b8180000db98000180000d3d2000067c9000032d300001ae8624c00004cd0f2430740000a0001600005d6168a80000b3d2000380000abdc000053c90001c00004fee000026e4800015f0510128240000934c0003800008bdc000043c6000020d480000fe24000700000efb80000738c000037a900001ac4800011e03ce0c818000600006000016f600006000014f600000bf82b609d3000004b9200018000043da00001fcd00000ed48000600000cf6800005f3400002b52000023a06d813490001c00000fee000006e3000002ea400001312000011801ba00000bf01880098e0000df837480305

theorem cut128 (cfg : Conditions G) : Excluded G roots 129 :=
  advance (lo := 128) cfg (cut127 cfg) part128 (by decide +kernel)

def part129 := unpack 0x17db17c617b317a0177f176c1759173816ed16cc16b916a6167716641643161415f315e015cd15ac158b157815651536151514d814b714a41491147014411420140d13ec13cb13aa13511330131d130a12e912d612b51278125712361215120211ef11ce11ad119a11871158113710fa10d910c610b31092106310421021100e0ffb0fcc0fab0f8a0f690f2c0f190ef80ed70eb60e950e660e290e160e030de20dcf0dae0d710d5e0d3d0d1c0cfb0ccc0cab0c980c770c560c350c140be50bc40b950b820b6f0b5c0b3b0b280b070af40ae10ab20a9f0a7e0a1709f609e309d009af099c097b093e091d090a08f708d608b508a20881086e084d080207e107ce07bb079a0779076607450732071106c606a5065a063906260613060005c305a205810560053f052c051904f804c904a80495047404530432040303e203cf03bc039b038803670354033302e802c702b4029302720251023e021d01fc01db019e018b016a01490128010700d8008d006c00210000
  0x55f802b7c00068000a0000b6c68000d00014000166a80000b7c2d68b452c8da000163ec0001c000380002bd0ae170000f0000acf5000056f9574d0000aae6000080001e00014e2f0000a6f4000060000e000148e51b2400028bd0000151e52c942080000a0e50000d0001e00013bed00009ef2729a000137cc00014000132a8000098f680004bf340002c38a9d27e89a5258d800012bab0001a0003800024bda00038000243dc000127e48f11f6d00008ee6000046eb0000233160001c0007800044c3c000223ce000300006000043490b0a000084f3800045790ec4181c00020b8c00034000780003ffb4000203c7e8680003ef1c0001f34c00030000600003d48f30a000078f300003bf1c0001db4e000103a3db8ea060001c0000e7ee000072e4000038ea80001c3140000e9837c2c00025308b81b8d6000180007800035f980003800034f9c0001b3c6a71a00c0003000019b580000cbeb000064e5800033f0c749000062d50000e000060f700002ff2800017b560000bb8b000061c172540000b76800006db16a0a000280005000070000568500006000054850000e0001e0000a5e28ab80004800027c280001624578155c53614084e15000026fac00050000e00004af70000e000048f7000025f8932238a800011b9600028000780002183c00010bd40003c000103d40003c0000fbd2000089e20c87f01e8a80000f39600028000780001c83c0000e3d40003c0000dbd40003c0000d3d2000075e1bc86b0198a80000cb96000099c22c876e18b2c0000c3500002c00058000b00002ef0b5c2c65800015fa40000ab98000053ac000028c40000c0001e00004bec000026f09058000047ca00014000043ec000020e600000feac00008b41e2500000ee2000058000f00001af580009000018f580009000016f580000df83320bb82acb000014e50000f000012f4800008f30000043580003c00003bd200001bcb00000cd5800009e81f0059280007800004fa80000239800000fac000006c4800005600b4800002fc09e81c901010000007650000b9b2e205940080a00000344

theorem cut129 (cfg : Conditions G) : Excluded G roots 130 :=
  advance (lo := 129) cfg (cut128 cfg) part129 (by decide +kernel)

def part130 := unpack 0x17db17c617b317a0177f176c1759173816ed16cc16b916a6167716641643161415f315e015cd15ac158b157815651536151514d814b714a41491147014411420140d13ec13cb13aa13511330131d130a12e912d612b51278125712361215120211ef11ce11ad119a11871158113710fa10d910c610b31092106310421021100e0ffb0fcc0fab0f8a0f690f2c0f190ef80ed70eb60e950e660e290e160e030de20dcf0dae0d710d5e0d3d0d1c0cfb0ccc0cab0c980c770c560c350c140be50bc40b950b820b6f0b5c0b3b0b280b070af40ae10ab20a9f0a7e0a1709f609e309d009af099c097b093e091d090a08f708d608c308a20881086e084d080207e107ce07bb079a0787076607450732071106c606a5065a063906260613060005c305a205810560053f052c051904f804c904a80495047404530432040303e203cf03bc039b038803670354033302e802c702b4029302720251023e021d01fc01db019e018b016a01490128010700d8008d006c00210000
  0x51f80297c00068000a0000b6c68000d00014000166a90000b7c2d68b452c8da000163ec0001c000380002bd0ae170000f0000acf5000056f9574d0000aae6000090001e00014e2f0000a6f4800060000e000148e51b2000028bd2000151e52c142090000a0e50000d0001e00013bed00009ef2729a000137cc00014000132a9000098f680004bf340002c38a9d27e89a5258d800012bab0001a0003800024bda00038000243dc000127e48f11f6d00008ee6000046eb0000233160001c0007800044cbc000223ce000300006000043490b0a000084f3800045790ec4181c00020b8c00034000780003ffb4000203c7e9680003ef1c0001f34c00030000600003d48f30a000078f300003bf1c0001db4e000103a3db8ea060001c0000e7ee000072e4000038ea80001c3140000e9837cac00025308b91b8d6000180007800035f980003800034f9c0001b3c6a71a00c0003000019b580000cbeb000064e5800033f0c748000062d50000e000060f700002ff2800017b560000bb8b000061c172140000b76900006db16a4a000280005000070000569500006000054950000e0001e0000a5e28ab80004000027ca80001624578155c53614084e15000026fac00050000e00004af70000e000048f7000025f8930238a800011b96000280007800021fa8000780002083c000103d40003c0000fbd0000089e21487f01e8a80000f39600028000780001cfa8000780001b83c0000dbd40003c0000d3d0000075e1c486b0198a80000cb96000099c22c076e18b2c0000c3520002c00058000b00002ef0b5c2c65800015fa00000ab98000053ac000028c48000c0001e00004bec000026f09058000047ca00014000043ec000020e600000feac00008b41e2500000ee2400058000f00001af580008000018f580008000016f580000df83300bb82acb000014e50000f000012f4000008f30000043580003c00003bd000001bcb00000cd5800009e81f2059280007800004fa80000239800000fac000006c4000005600b4900002fc09e81c801012000007650000b9b2e245940080a00000344

theorem cut130 (cfg : Conditions G) : Excluded G roots 131 :=
  advance (lo := 130) cfg (cut129 cfg) part130 (by decide +kernel)

def part131 := unpack 0x16f616e316d016bd169c16891668165516421613160015df1578155715441531151014fd14dc149f147e146b145814371416140313e213cf13ae13631342132f131c12fb12da12c712a6129312721227120611bb119a1187117411611124110310e210c110a0108d107a1059102a10090ff60fd50fb40f930f640f430f300f1d0efc0ee90ec80eb50e940e490e280e150df40dd30db20d9f0d7e0d5d0d3c0cff0cec0ccb0caa0c890c680c390bee0bcd0bba0ba70b940b730b600b3f0b2c0b190aea0ad70ab60a4f0a2e0a1b0a0809e709d409b3097609550942092f090e08fb08da08b908a60885083a0819080607f307d207bf079e077d076a074906fe06dd06920671065e064b063805fb05da05b905980577056405510530050104e004cd04ac048b046a043b041a040703f403d303c0039f038c036b032002ff02ec02cb02aa0289027602550234021301d601c301a201810160013f011000c500a4008f007a00210000
  0x1b7c00058000b0000e00015f0b0000c00015b0b0001c0003c0002afcaa47000090000a885800058c9610573958c54914e2b0000a6f50000b0001c000147ee0001c000143ee0000a4f28a4a01580004ff2800058000f00009c0780004dfac000780004cfac000780004bfa4000277c9a92620961580004af2800058000f00009207800048fac0007800047fac0007800046fa400024fc90923a08c15800045f2800029789e9251c8a65000044ea000050000a0001400010fe43390aca000084f4800041f3000020b5800010388000180003c0001fbd80000ffe3e8b00001f396000280001ebd80000f3cc000078d500003de8ee4b000076c40000a0001e0000e7ea000120000e3ea000120000dfea000074f1ca47071b9940000dbcb0001e0000d7e900006ae6000034eb00007800033fa400019b940000cbaa00006cd1a2064258000f000062f5800030f30000183580000bf89000063c17ad000011184058eb22e820000172ca0002c0005800070000589580006000056958000e0001e0000a9e29a380004000028cac00016a459815dc55614885015800027fa800058000e00004cf70000e00004af7000026f8970248ac000123940002c0007800022fac000780002183c00010bd60003c000103d000008de22488301f8ac0000fb940002c000780001dfac000780001c83c0000e3d60003c0000dbd0000079e1d486f01a8ac0000d39400009dc23c07ae19b280000cb520002800050000a000030f0bdc2e65000016fa00000b398000057ac00002ac48000c0001e00004fec000028f0985800004bcb00014000047ec000022e6000010ea80000934202580000fe2400050000f00001cf50000800001af500008000018f500000ef83700cb82eca000016e58000f000014f4000009f3000004b580003c000043d000001fca00000ed500000ae82320692c0007800005fac00002b98000013ac000008c4000006600f69000031c0a6c1e80181200000b650037f801c7c0002cac5b901200370098a00000344

theorem cut131 (cfg : Conditions G) : Excluded G roots 132 :=
  advance (lo := 131) cfg (cut130 cfg) part131 (by decide +kernel)

def part132 := unpack 0x137913641351133e132b131812f712e412c3126a12491236121511f411e111c0119f118c116b114a1137112410f510d410c110a0107f1050103d101c0ffb0fe80fc70fa60f770f100efd0eea0ec90eb60e950e580e370e240e030de20dc10dae0d8d0d6c0d4b0d0e0cfb0ce80cc70cb40c930c560c350c220c010be00bbf0b900b530b400b2d0afe0add0aca0aa90a880a750a540a3309f609d509c209a10980095f093e092b090a08e908c808a7086a085708440823081007ef07b20791077e075d073c071b070806e706c606a5066806550634061305f205d105a2056505440531051e04fd04ea04c9048c046b04580437041603f503e203c103a0037f03420321030002df02cc02b90298028502640227020601f301d201b10190017d015c013b011a00dd00bc009b007a003d0000
  0x137e009df000120002400048000d000092668000d0000906680004ae129649d12304782400023bcc00038000233dc000117c60001e000113eb000088e30000f000086f5000042f1800068000d000083b20a9a000103ec0001c0000ffee00007ee600004070fb2c0001a0000f7a600007af60000e000078f700003bf300001e787696000046f115a43d90943e38ea0600018000240001cbd8000240001c3d80000e7e38d8df4c00006ee30000900006cf6800035f340001ab4c000240001a3da0000cfcd000066d3000036e8d3632d18000300009000062f480009000060f4800031f8c2e2f81800017b9800018000173d20000b7c900005ad300002ee8b24c000074d192458740000a000160000ad62a8a8000153d20003800014bdc0000a3c90001c00009fee00004ee4800029f0a10268240001334c0003800012bdc000093c6000048d4800023e240007000022fb80001138c000087a9000042c4800025e08ce2081800060000600003ef60000600003cf600001ff87b61dd300000eb92000180000e3da00006fcd000036d480006000034f6800019f340000cb52000073a1ad863490001c00005fee00002ee3000016ea40000b312000061815ba000015f04080a98e00005365000120003c00009bd20001c000093d200004fe12c04609000022e30000f000020f300000ff2400007b520001c000073cc000037c900001ad4800010e83ae0c8180000631400002f6a000016a2800090001e000027e90000e000023e9000014f04a01004800007f180007800006f9800003392000017a90000e000013e6000008e4800003ea400003b40a70180c00000b8a000004b5000001d140000a281540080a00012f44b480304

theorem cut132 (cfg : Conditions G) : Excluded G roots 133 :=
  advance (lo := 132) cfg (cut131 cfg) part132 (by decide +kernel)

def part133 := unpack 0x137913641351133e132b131812f712e412c3126a12491236121511f411e111c0119f118c116b114a1137112410f510d410c110a0107f1050103d101c0ffb0fe80fc70fa60f770f100efd0eea0ec90eb60e950e580e370e240e030de20dc10dae0d8d0d6c0d4b0d0e0cfb0ce80cc70cb40c930c560c350c220c010be00bbf0b900b530b400b2d0afe0add0aca0aa90a880a750a540a3309f609d509c209a10980095f093e092b090a08e908c808a7086a085708440823081007ef07b20791077e075d073c071b070806e706c606a5066806550634061305f205d105a2056505440531051e04fd04ea04c9048c046b04580437041603f503e203c103a0037f03420321030002df02cc02b90298028502640227020601f301d201b10190017d015c013b011a00dd00bc009b007a003d0000
  0x11fe0091f000120002400048000d000092768000d0000907680004ae129649d12304782400023bce00038000233dc000117c70001e000113eb000088e38000f000086f5000042f1c00068000d000083b20a9a000103ec0001c0000ffee00007ee600004070fb2c0001a0000f7a700007af60000e000078f700003bf300001e787696000046f115a43d90943e30ea0700018000240001cbd8000240001c3d80000e7e38d8df4c00006ee38000900006cf6800035f340001ab4e000240001a3da0000cfcd000066d3800036e8d3632d1c000380009000062f480009000060f4800031f8c2c2f81c00017b980001c000173d20000b7c900005ad380002ee8b24c000074d192458640000a000160000ad62a8a8000153d20003800014bdc0000a3c90001c00009fee00004ee4800029f0a10268240001334e0003800012bdc000093c7000048d4800023e240007000022fb80001138e000087a9000042c4800025e08cc2081c00060000700003ef60000700003cf600001ff87b61dd300000eb920001c0000e3da00006fcd000036d480007000034f6800019f340000cb52000073a1ad863490001c00005fee00002ee3800016ea40000b312000061815b2000015f04080a9cc00005365000120003c00009bd200018000093d200004fe12c04609000022e38000f000020f380000ff2400007b520003c000073cc000037c900001ad4800010e83ac0c81c0000631400002f6a000016a2800090001e000027e90000c000023e9000014f04a01004800007f1c0007800006f9c00003392000017a90001e000013e6000008e4800003ea400003b40a60180e00000b8a000004b5000001d140000a281540080a00012f44b480304

theorem cut133 (cfg : Conditions G) : Excluded G roots 134 :=
  advance (lo := 133) cfg (cut132 cfg) part133 (by decide +kernel)

def part134 := unpack 0x10e910d410bf10aa10971084107110421021100e0ffb0fcc0fab0f980f850f640f350eea0ec90eb60ea30e820e6f0e4e0e2d0df00dcf0dae0d9b0d880d590d460d250cf60cd50cb40ca10c8e0c6d0c3e0c1d0bfc0bb10b900b7d0b5c0b490b280b150af40ab70aa40a830a620a330a1209f109d009bd09aa0989096809550942091308f208b508940881086e084d081e07fd07dc07c907b6078707660745072406e706d406b30692067106500621060e05ed05cc05ab058a0569053a04fd04ea04d704a80487047404530432041f040c03eb03d803b7037a0359031c02fb02e802d502a60285026402430222020f01fc01db01c801a7016a01490128010700ca00a9008800590000
  0xffe0081f0041f80217c00060000f0001e0000fc83e8bc0001f3d80003c000780003d70f3af000078f6000070000c0000ebe7000076f1d14e0000ffe3dd8eea399300001cb96000340007800037fb400070000368b80001b3da0000e1e3720d62d00006ae6000034eac00078000f000067e19b5e0001c000193ce0000cbe3192c00018b980000c3ac0000e0001800017bce0000bfe2ea9c000173980000b7ac000071d1a30605168960000b38a0001e0000ae6f000100000abe8000120000a7e9000056f152452830000e000050f7000027f1800014784e53800026eac000133160000976a000120003c000121de00008fe9000180003000011544425800021fa4000127c46810812000083c80001a0003c0000fbda00007fe1ebb40000f392000077a800018000300000e54382580001bfa00000db9200006ba9000040d0ea434040000e000032f7000018f1c0000c35600005f8b000033c0b9cc000380000b3dc000057c700002ad5800014e2c0000a2cc00005b613ba8000162c4a7098940002c000580001220464a000022f48000e000020f700000ff2400050000b00001cf58000b00001af580000ef83680c92800006392000043c0f402e09000016d40000b0001600002880992800004bd2000023cc000010d6000007e2000050000b00000cf58000b00000af5800006f8168049280000239000000fa9000006c480000ae01d202820000012ce00000746000025a009ca00010744149030403802c4

theorem cut134 (cfg : Conditions G) : Excluded G roots 135 :=
  advance (lo := 134) cfg (cut133 cfg) part134 (by decide +kernel)

def part135 := unpack 0x10a3108e107b1068105510340ff70fd60fc30fa20f810f6e0f4d0f2c0f190ef80ed70ec40ea30e820e530e080de70dd40dc10da00d8d0d6c0d590d380d170ccc0cab0c8a0c690c560c430c220c0f0bee0bb10b900b7d0b5c0b3b0b1a0b070ae60ac50aa40a670a540a330a1209f109d009af098009430922090f08fc08e908ac088b0878086508440831081007fd07dc07bb0770074f073c0729070806f506d406c106a0067f0634061305d605c305a2058105600531051004ef04ce04bb04a8048704740453041603f503e203c103a0037f036c034b032a030902cc02b90298027702560235021401e501c401b10190016f014e012d010c00eb00bc007f005e00210000
  0x32f8019fc000480009000080000faa900007f51f907c3480003df94000700003cfb80001e38a000140001dbd20000ebc9000080000e725000072f48000e000070f7000037f240001c786e5480003d70ef23a20da0500006cd3800050001e0000d3e5000120000cfe90001e0000caa9000064f200003578d123320c605000062e6000030eb00001830e00024000600002efb0000600002dfb000017bc5c4168d20000b3c50000a0000afec000056e600002aea40002800029fb000014b980000a3a9000058d151050028000a00004eb5000026f9400013392000097a900004ac2800027e092c700006bc17d84843800023d980002800090000800008b222208605000042f6800050001e00007fe50001200007be90001e000076a900003af2000020787d21e207205000038e6800050001e00006be500012000067e90001e000062a9000030f200001b7869219205e0500002ee6800020f06f816db40002800015fa40000ab92000053a500002cd0a10e00004f8a000026b5000012d1800048000c000022f60000c000020f6000011f84280f9a400007b8a00014000073d8000037cc00001ad480005000018f600000bf3000005b5200003ba0ca02a05000140000276a000012f2800008f240000435200001f85000014c039cc00001b670001c000017ee00000ae3800004e940000231200000f69000006a2800006500ac7000046a091c0443000001ca000020648050091000000303

theorem cut135 (cfg : Conditions G) : Excluded G roots 136 :=
  advance (lo := 135) cfg (cut134 cfg) part135 (by decide +kernel)

def part136 := unpack 0x10791064104f103a102510100ffd0fea0fd70fc40fa30f900f6f0f160ef50ee20ec10ea00e8d0e6c0e4b0e380e170df60de30dd00da10d800d6d0d4c0d2b0cfc0ce90cc80ca70c940c730c520c230bbc0ba90b960b750b620b410b040ae30ad00aaf0a8e0a6d0a5a0a390a1809f709ba09a7099409730960093f090208e108ce08ad088c086b083c07ff07ec07d907aa07890776075507340721070006df06a20681066e064d062c060b05ea05d705b60595057405530516050304f004cf04bc049b045e043d042a040903e803c703b40393037203510314030102e002bf029e027d024e021101d401bf01aa0135011400ff00ea00d500c000ab009600210000
  0x1efe00fdf007ff80407c0183e00c3f000120002400048000d000076768000d0000747680003ce0f163bd0eb0398240001cbce000380001c3dc0000dfc70001e0000dbeb00006ce38000f00006af5000034f1c00068000d000067b19a9a0000cbec0001c0000c7ee000062e600003270c32c0001a0000bfa700005ef60000e00005cf700002df3000017785a96000038f0dda35d8d143030b207000180002400015bd800024000153d80000afe2ad8a74c000052e380009000050f6800027f3400013b4e00024000133da000097cd00004ad3800028e89b624d1c000380009000046f480009000044f4800023f88ac2181c00010b980001c000103d200007fc900003ed3800020e87a4c000058d12243c640000a0001600007561c8a80000e3d2000380000dbdc00006bc90001c000067ee000032e480001bf0690188240000c34e000380000bbdc00005bc700002cd4800015e240007000014fb80000a38e00004fa9000026c4800017e054c1281c000600007000022f600007000020f6000011f84360fd3000007b920001c000073da000037cd00001ad480007000018f680000bf3400005b5200003ba0cd82b490001c000027ee000012e3800008ea400004312000029807b200000ef0248039cc0000f783d481b05007df803e7c0001ff07e91f607c703180b40280a000013640081f80417c0213e010bf0086f8041fc000022807901a005701180350080800000323

theorem cut136 (cfg : Conditions G) : Excluded G roots 137 :=
  advance (lo := 136) cfg (cut135 cfg) part136 (by decide +kernel)

def part137 := unpack 0x10e910d410bf10aa109710841071105010130ff20fdf0fbe0f9d0f8a0f690f480f350f140ef30ee00ebf0e9e0e6f0e240e030df00ddd0dbc0da90d880d4b0d2a0d170cf60cd50cb40ca10c800c5f0c3e0c010be00bcd0bac0b8b0b780b570b360b070ae60ad30ac00a910a700a4f0a2e0a0d09de09a10980096d095a09390926090508c808a70894087308520831081e07fd07dc07bb077e075d074a0729070806e706c606a5067606550642062f061c05df05be05ab05980577056405430530050f04ee04a30482046f045c043b0428040703f403d303b203670346030902f602d502b40293026402430222020f01ee01cd01ac018b016a0149011a00dd00bc007f005e00210000
  0x223e010ff002af8015fc0004800090000c0000fae900007f71f987c3480003df9c000700003cfb80001e38e0001c0001dbd20000ebc90000c0000e727000072f48000e000070f7000037f240001c786e7480003d70ef23a30da0700006cd280009000180000d3ec000180000cfec00006af1a186634800032f1c0003800031fb000018b980000c3a90000e0000bfec00005ee600002eea400019346061700e0000b7850000e0000b2c5000058f58000e000056f700002af2c00015f854a5800029ea800078000f000051e1435e00009feb00004ee6000026eb0000133140000a5825da80001af05a61290a00009364000120002800011bd400028000113d400008fe22b08669000042e380007000040f500001ff280000fb520001c0000f3d4000077ca00003ad4800020e87ac1c81c0000e30a0001c0000dbca00006bca000034d5000019e240000cace00006f618a140000c2880001c00048000600002e90b582c03800015fb400038000f000028f380009000026f48000f00002474800011f980000a7c27909582203800010f3400038000f00001ef38000900001cf48000f00001a7480000cf9800007fc1d906d8180380000bf340000ab820c05ada0001c000053d2000027c9000012d380000ae822c5000010c5000007da80003800006fb40000339a000017a500000ac4800004da40000228e00001d403b1000012282f60194800000b280000819201c0464000001c0c00020e082200846000002e2

theorem cut137 (cfg : Conditions G) : Excluded G roots 138 :=
  advance (lo := 137) cfg (cut136 cfg) part137 (by decide +kernel)

def part138 := unpack 0x10a3108e107b106810471034101310000fdf0f940f730f600f3f0f1e0efd0edc0ec90eb60e870e660e530e320e110de20dc10dae0d8d0d6c0d4b0d380d170cf60cc70cb40c930c720c510c300c010bb60b950b820b610b4e0b2d0b0c0add0abc0a9b0a7a0a670a540a250a0409f109d009af0980095f093e091d090a08e908c808a70894087308520823081007ef07ce07ad078c075d073c0729070806e706c606a506840655060a05e905d605c3059405730560053f051e050b04ea04c9048c046b04580437041603f503d403c103a0037f035e033d030002df02cc02ab028a026902480227020601f301d201b10190016f014e012d00f000cf00a0007f004200210000
  0x23f80127c00048000a00007ef48000a00007cf50000a00007af500003ff8fb43da0f269000078e40000b000076c580003afb40001d39a0000e7a800012000280001c687034800037fb40007000036fb80001b39a0000ddc358340001ab50000240001a2920000cee4000066f68000e000064f7000031f34000197862168000b000060c580002ffb400017b9a0000bba4000061d171500000efa3928d282d92000016b0a00038000163dc0003800015bdc0000abc4000057e150900000a7ab000052c5800028d9400048000a00004fa138d200009bed0001c000097ee00004ae680002670924d000048d2800023e2000011ad00002c0001131600008705000042f68000e000040f700001ff3400010783e368000900003ca480001dfb40000eb9a000073a500003dd0e1c800006f880001c00006bee000034e2000019eac0000cb1600006368000036b0c1500000b3628408a8178140000ba8e00028000580001658562a00002af48000e000028f7000013f240007000012fb800009392000053c13204669000022d40000e000020f700000ff2000007b5200003b890001c000037ee00001ae400000cea40000631200004380e202e48000016b280008000014f6800009f3400004b4a00002389000010b4800007d200004000006fb40000339a000017a500000ac4800004da40000229000002b407200e0500000693800016c80a8700000483000040c100a01a18000009c6000002c2

theorem cut138 (cfg : Conditions G) : Excluded G roots 139 :=
  advance (lo := 138) cfg (cut137 cfg) part138 (by decide +kernel)

def part139 := unpack 0x112b1116110110ec10d910c610b3109210551034102110000fdf0fcc0fab0f8a0f770f560f350f220f010ee00eb10e660e450e320e1f0dfe0deb0dca0d8d0d6c0d590d380d170cf60ce30cc20ca10c800c430c220c0f0bee0bcd0bba0b990b780b490b280b150b020ad30ab20a910a700a4f0a2009e309c209af099c097b09680947090a08e908d608b5089408730860083f081e07fd07c0079f078c076b074a0729070806e706b8069706840671065e0621060005ed05da05b905a6058505720551053004e504c404b1049e047d046a04490436041503f403a90388034b0338031702f602d502a60285026402510230020f01ee01cd01ac018b015c011f00fe00c100a0007f005e00210000
  0x89f80457c0067e0035f0001200024000300003fba4000205c8061f8920000fbe70001c0000f7ee00007ae380007000078f480003bf24000300003ac9c0001d3d2000380001cbdc0000e3c9000073e1c1d20000f9c3cc8ecc3781c0001bb4a000240006000035fb00006000034fb00001b3c6a61a0920000cfc70000e0000cbec000064e6000031ea40003800030fb0000183980000bfa9000066d18985e0380002ee14000380002db1400016bd600038000163dc0000afcb000059e15a960000abaa0001e0003c00014f852d7800028fac0001439800009fac00004ec500002a609b6a00006dc17184c42800025d9000048000a000048f50000a000046f5000024f88ec229240001138e0001c00010bd4000083ca000040d48000700003ef500001ef280000f352000087a1fb0760700003ac280007000038f280001bf280000db5400006b89000034b380001cd86685000032a20000700012000180000c242f60b80e00005bed0000e0003c0000abce000240000a3d20003c000099d200004be600002bf0a642760900e000047cd0000e0003c000083ce0002400007bd20003c000071d2000037e6000021f07e41d60680e000033cd00002ce08b018b680007000016f480000af240000534e00002fa09b1400004b140000236a0000e00001fed00000ee6800006e94000033120000176900000aa38000085012c400004aa0c580852000003ca000020e48270199000000b0200000471800001b0c000215884300844000002a1

theorem cut139 (cfg : Conditions G) : Excluded G roots 140 :=
  advance (lo := 139) cfg (cut138 cfg) part139 (by decide +kernel)

def part140 := unpack 0x10e510d010bd10aa108910761055104210210fd60fb50fa20f810f600f3f0f1e0f0b0ef80ec90ea80e950e740e530e240e030df00dcf0dae0d8d0d7a0d590d380d090cf60cd50cb40c930c720c430bf80bd70bc40ba30b900b6f0b4e0b1f0afe0add0abc0aa90a960a670a460a330a1209f109c209a10980095f094c092b090a08e908d608b50894086508520831081007ef07ce079f077e076b074a0729070806e706c60697064c062b0618060505d605b505a205810560054d052c050b04ce04ad049a0479045804370416040303e203c103a0037f03420321030e02ed02cc02ab028a026902480235021401f301d201b10190016f0132011100e200c100840063004200210000
  0x4be0027f0001200028000203d2000280001fbd4000280001f3d4000103e3fd0fa83d9a40001eb900002c0001e3160000efed000076e680003aea000048000a000073a1c8d20000e3ed0001c0000dfee00006ee680003870da0d00006cd40000900006aa4800034b900001a3da0003800019bdc0000cbcd000067e1909a0002c00018b160000c3ed000060e680002fe9000018f45e5400003ce8e8a35a0ba2800005cc28000e00005af70000e000058f700002bf100001678561400002aeac000153160000a765000120002800014685034800027fb40007000026fb80001339a00009dc258b400012b4a00009388000048b40000b000046c5800022c14000113da0003800010bdc000083cd000043e100da000240000fa9200007bed00003ce680001de940000ff43a7200001ce20000700001bfb80000db8800006bab000034c5800019da00000e2c325400002dd8a5023a06205000030a38000a0001600005d6169280000b3d2000380000abdc000053c90001c00004fee000026e4800015f0508129a4000093500003800008bdc000043c8000020d480000fe24000700000efb800007390000037a900001ac4800011e03c80c8a0000062ca0002000005bda00002bcd000014d2800009e2400004ad2000023480001000001fed00000ee6800006e94000033120000176900000aa400000bd0208048140000224e00005f203a1c00001a0c000107041280a8600000471800001b040000094400000282

theorem cut140 (cfg : Conditions G) : Excluded G roots 141 :=
  advance (lo := 140) cfg (cut139 cfg) part140 (by decide +kernel)

def part141 := unpack 0x11af119a11851170115d114a1129111610f510e210c1107610551042102110000fdf0fbe0fab0f980f690f480f350f140ef30ec40ea30e900e6f0e4e0e2d0e1a0df90dd80da90d960d750d540d330d120ce30c980c770c640c430c300c0f0bee0bbf0b9e0b7d0b5c0b490b360b070ae60ad30ab20a910a620a410a2009ff09ec09cb09aa0989097609550934090508f208d108b0088f086e083f081e080b07ea07c907a807870766073706ec06cb06b806a50676065506420621060005ed05cc05ab056e054d053a051904f804d704b604a3048204610440041f03e203c103ae038d036c034b032a030902e802d502b40293027202510230020f01d201b1018201610124010300e200c100a00063004200210000
  0x8bf80467c0023e0013f0001200028000213d20002800020bd400028000203d400010be41d10283f9240001fb900002c0001f3160000f7ed00007ae680003cea000048000a000077a1d8920000ebed0001c0000e7ee000072e680003a70e20d000070d40000900006ea4800036b900001b3da000380001abdc0000d3cd00006be1a0da0002c00019b160000cbed000064e6800031e9000019f4625400003ee8f0a37a0c228000060c28000e00005ef70000e00005cf700002df1000017785a1400002ceac000163160000af65000120002800015685424800029fb40007000028fb80001439a0000a5c278b400013b4a00009b8800004cb40000b00004ac5800024c14000123da0003800011bdc00008bcd000047e1109a0002400010a92000083ed000040e680001fe9400010f43e7200001ee20000700001dfb80000eb88000073ab000038c580001bda00000f2c365400002fd8ad025a06a05000034a38000a000160000656189a80000c3d2000380000bbdc00005bc90001c000057ee00002ae4800017f0588149240000a3500003800009bdc00004bc8000024d4800011e240007000010fb80000839000003fa900001ec4800013e04480e8a0000072ca0002000006bda000033cd000018d280000be2400005ad200002b4800010000027ed000012e6800008e940000431200001f6900000ea400000dd0288068140000324e000067205a1c00002a0c00010f04328128600000871000003b040000194600000a830000894220c04208000019800000088000000220

theorem cut141 (cfg : Conditions G) : Excluded G roots 142 :=
  advance (lo := 141) cfg (cut140 cfg) part141 (by decide +kernel)

end
/-- Every nonempty graph through order 16 with minimum degree at least
three contains a square or an octagon. -/
theorem small_order (hn : n ≤ 16) (v : Fin n) (hd : ∀ x, 3 ≤ G.degree x)
    (h4 : ¬ cycleGraph 4 ⊑ G) : cycleGraph 8 ⊑ G := by
  by_contra h8
  have cfg : Conditions G := ⟨hn, hd, h4, h8⟩
  have no := cut141 cfg 141 (by decide)
  change ¬ Embeds G (blank 1) at no
  exact no ⟨fun _ => v, _, start (by decide) hd (by intros; omega)⟩

end SmallOctagon

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro n G inst conn _ degrees pairs hn
  obtain ⟨v⟩ := conn.nonempty
  exact SmallOctagon.small_order hn v
    (fun x => (degrees x).elim (fun e => e.ge) (fun e => by omega))
    (SmallOctagon.not_copy_four pairs)
