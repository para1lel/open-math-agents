import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1

/-
For a Young diagram with two row lengths, use the three rectangular blocks
of sizes a × b, a × d and c × b (in reading order). The minimum of the
row/column cut bounds is a concave function of k. Its increments are the
required colour-class sizes. Discrete conjugacy gives the total capacity
inequalities for distributing these sizes over the two arms, leaving the
remaining entries for the upper left block. Two successive applications
of a Hall splitting argument then assign the entries to rows and columns.

The three-block plan follows the notes by @minimumnz and @ordinarybob.
The supremum argument is adapted from @Genbox's rectangular case R1.H1.
-/

namespace TwoRows

open Finset

private abbrev Slots {J : Type} (w : J → ℕ) := Σ j, Fin (w j)

section Layers
variable {J K : Type} [Fintype J] [Fintype K]

/-- One layer of a regular system of quotas. Each colour must choose
one block and block j must receive exactly w j colours. -/
private lemma layer (w : J → ℕ) (m : J → K → ℕ) {n : ℕ} (hn : 0 < n)
    (row : ∀ j, ∑ k, m j k = n * w j) (col : ∀ k, ∑ j, m j k = n) :
    ∃ t : J → K → ℕ, (∀ j k, t j k ≤ m j k) ∧
      (∀ j, ∑ k, t j k = w j) ∧ ∀ k, ∑ j, t j k = 1 := by
  classical
  let nbr := fun k => univ.filter (fun j => 0 < m j k)
  let slots := fun s : Finset J => s.sigma (fun j => (univ : Finset (Fin (w j))))
  have count (s) : (slots s).card = ∑ j ∈ s, w j := by simp [slots,card_sigma]
  have hall (s : Finset K) : s.card ≤ (s.biUnion fun k => slots (nbr k)).card := by
    let a := s.biUnion nbr
    have sub : slots a ⊆ s.biUnion (fun k => slots (nbr k)) := by
      rintro ⟨j,i⟩ h
      obtain ⟨k,hk,hj⟩ := mem_biUnion.mp (mem_sigma.mp h).1
      exact mem_biUnion.mpr ⟨k,hk,mem_sigma.mpr ⟨hj,mem_univ _⟩⟩
    apply le_trans _ (card_le_card sub)
    rw [count]
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n*s.card = ∑ k ∈ s, n := by simp [mul_comm]
      _ = ∑ k ∈ s, ∑ j ∈ a, m j k := by
        refine sum_congr rfl fun k hk => ?_
        rw [← col k]
        symm
        refine sum_subset (subset_univ _) fun j _ hj => ?_
        exact Nat.eq_zero_of_not_pos fun h => hj (mem_biUnion.mpr
          ⟨k,hk,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
      _ ≤ ∑ j ∈ a, ∑ k, m j k := by
        rw [sum_comm]
        exact sum_le_sum fun _ _ => sum_le_sum_of_subset (subset_univ _)
      _ = n * ∑ j ∈ a, w j := by simp only [row,mul_sum]
  obtain ⟨f,hf,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective _).mp hall
  have size : Fintype.card K = Fintype.card (Slots w) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    apply Nat.eq_of_mul_eq_mul_left hn
    calc
      n * Fintype.card K = ∑ k, ∑ j, m j k := by simp [col,mul_comm]
      _ = n * ∑ j, w j := by rw [sum_comm]; simp only [row,mul_sum]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,size⟩)
  refine ⟨fun j k => if (f k).1 = j then 1 else 0,?_,?_,?_⟩
  · intro j k
    dsimp only
    split
    · next he => rw [← he]; exact (mem_filter.mp (mem_sigma.mp (mem k)).1).2
    · exact Nat.zero_le _
  · intro j
    change (∑ k, if (e k).1 = j then 1 else 0) = w j
    rw [e.sum_comp (fun x => if x.1 = j then 1 else 0),Fintype.sum_sigma]
    calc
      _ = ∑ i, if i = j then w i else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases h : i = j <;> simp [h]
      _ = _ := by simp
  · intro k
    simp

private lemma split_reg (w : J → ℕ) (n : ℕ) (m : J → K → ℕ)
    (row : ∀ j, ∑ k, m j k = n * w j) (col : ∀ k, ∑ j, m j k = n) :
    ∃ t : Fin n → J → K → ℕ, (∀ j k, ∑ i, t i j k = m j k) ∧
      (∀ i j, ∑ k, t i j k = w j) ∧ ∀ i k, ∑ j, t i j k = 1 := by
  induction n generalizing m with
  | zero =>
    refine ⟨Fin.elim0,?_,fun i => i.elim0,fun i => i.elim0⟩
    intro j k
    have h := single_le_sum (f := m j) (fun _ _ => Nat.zero_le _) (mem_univ k)
    rw [row,zero_mul] at h
    simp [Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    obtain ⟨v,le,r,c⟩ := layer w m (Nat.succ_pos n) row col
    obtain ⟨t,t₁,t₂,t₃⟩ := ih (fun j k => m j k - v j k)
      (by intro j; rw [sum_tsub_distrib _ (fun k _ => le j k),row,r,Nat.succ_mul];omega)
      (by intro k; rw [sum_tsub_distrib _ (fun j _ => le j k),col,c];omega)
    refine ⟨Fin.cons v t,?_,?_,?_⟩
    · intro j k
      rw [Fin.sum_univ_succ]
      simp [t₁,Nat.add_sub_of_le (le j k)]
    · intro i
      cases i using Fin.cases with
      | zero => simpa using r
      | succ i => simpa using t₂ i
    · intro i
      cases i using Fin.cases with
      | zero => simpa using c
      | succ i => simpa using t₃ i

/-- Pad the quota table by one spare block to saturate all colours. -/
private lemma split_le (w : J → ℕ) (n : ℕ) (m : J → K → ℕ)
    (row : ∀ j, ∑ k, m j k = n * w j) (col : ∀ k, ∑ j, m j k ≤ n) :
    ∃ t : Fin n → J → K → ℕ, (∀ j k, ∑ i, t i j k = m j k) ∧
      (∀ i j, ∑ k, t i j k = w j) ∧ ∀ i k, ∑ j, t i j k ≤ 1 := by
  let w' : Option J → ℕ := fun j => j.elim (Fintype.card K - ∑ j, w j) w
  let m' : Option J → K → ℕ := fun j k => j.elim (n - ∑ j, m j k) (fun j => m j k)
  have row' (j) : ∑ k, m' j k = n * w' j := by
    cases j with
    | some j => exact row j
    | none =>
      change (∑ k, (n - ∑ j, m j k)) = n * (Fintype.card K - ∑ j, w j)
      rw [sum_tsub_distrib _ (fun k _ => col k),sum_comm,Nat.mul_sub]
      simp [row,mul_sum,mul_comm]
  have col' (k) : ∑ j, m' j k = n := by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel (col k)
  obtain ⟨t,t₁,t₂,t₃⟩ := split_reg w' n m' row' col'
  refine ⟨fun i j => t i (some j),fun j k => t₁ (some j) k,fun i j => t₂ i (some j),?_⟩
  intro i k
  have h := t₃ i k
  rw [Fintype.sum_option] at h
  exact le_trans (Nat.le_add_left _ _) h.le

private lemma split_pair (a b d : ℕ) (x y : K → ℕ)
    (hx : ∑ k, x k = a*b) (hy : ∑ k, y k = a*d) (h : ∀ k, x k + y k ≤ a) :
    ∃ X Y : Fin a → K → ℕ,
      (∀ k, ∑ i, X i k = x k) ∧ (∀ k, ∑ i, Y i k = y k) ∧
      (∀ i, ∑ k, X i k = b) ∧ (∀ i, ∑ k, Y i k = d) ∧
      ∀ i k, X i k + Y i k ≤ 1 := by
  obtain ⟨t,t₁,t₂,t₃⟩ := split_le (fun j : Bool => if j then b else d) a
    (fun j => if j then x else y)
    (by intro j; cases j <;> simp [hx,hy])
    (by intro k; simpa only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_comm] using h k)
  refine ⟨fun i => t i true,fun i => t i false,t₁ true,t₁ false,
    fun i => t₂ i true,fun i => t₂ i false,?_⟩
  intro i k
  simpa only [Fintype.sum_bool] using t₃ i k

end Layers

/-- A matrix of weights on the three rectangles. -/
private structure Board (a b c d : ℕ) where
  x : Fin a → Fin b → ℕ
  y : Fin a → Fin d → ℕ
  z : Fin c → Fin b → ℕ

variable {a b c d : ℕ}
private def mass {m n : ℕ} (x : Fin m → Fin n → ℕ) := ∑ i, ∑ j, x i j
private def Board.total (B : Board a b c d) := mass B.x + mass B.y + mass B.z
private def Board.feasible (B : Board a b c d) (k : ℕ) :=
  (∀ i, (∑ j, B.x i j) + (∑ j, B.y i j) ≤ k) ∧ (∀ i, ∑ j, B.z i j ≤ k) ∧
  (∀ j, (∑ i, B.x i j) + (∑ i, B.z i j) ≤ k) ∧ (∀ j, ∑ i, B.y i j ≤ k)

private lemma realize {K : Type} [Fintype K] (x y z : K → ℕ)
    (hx : ∑ k, x k = a*b) (hy : ∑ k, y k = a*d) (hz : ∑ k, z k = c*b)
    (r : ∀ k, x k + y k ≤ a) (r' : ∀ k, z k ≤ c)
    (v : ∀ k, x k + z k ≤ b) (v' : ∀ k, y k ≤ d) :
    ∃ B : K → Board a b c d, (∀ i j, ∑ k, (B k).x i j = 1) ∧
      (∀ i j, ∑ k, (B k).y i j = 1) ∧ (∀ i j, ∑ k, (B k).z i j = 1) ∧
      (∀ k, (B k).feasible 1) ∧ ∀ k, (B k).total = x k + y k + z k := by
  obtain ⟨X,Y,X₁,Y₁,X₂,Y₂,XY⟩ := split_pair a b d x y hx hy r
  obtain ⟨Z,_,Z₁,_,Z₂,_,Z₃⟩ := split_pair c b 0 z (fun _ => 0) hz (by simp) (by simpa using r')
  obtain ⟨W,W₁,W₂,W₃⟩ := split_le (fun _ : Fin a ⊕ Fin c => 1) b (Sum.elim X Z)
    (by rintro (i|i) <;> simp [X₂,Z₂])
    (by intro k; simpa [Fintype.sum_sum_type,X₁,Z₁] using v k)
  obtain ⟨U,U₁,U₂,U₃⟩ := split_le (fun _ : Fin a => 1) d Y
    (by intro i; simp [Y₂]) (by simpa only [Y₁] using v')
  refine ⟨fun k => ⟨fun i j => W j (.inl i) k,fun i j => U j i k,fun i j => W j (.inr i) k⟩,
    fun i j => W₂ j (.inl i),fun i j => U₂ j i,fun i j => W₂ j (.inr i),?_,?_⟩
  · intro k
    unfold Board.feasible
    simp only [W₁,U₁,Sum.elim_inl,Sum.elim_inr]
    refine ⟨fun i => XY i k,fun i => le_trans (Nat.le_add_right _ _) (Z₃ i k),?_,fun j => U₃ j k⟩
    intro j
    simpa only [Fintype.sum_sum_type] using W₃ j k
  · intro k
    simp only [Board.total,mass,W₁,U₁,Sum.elim_inl,Sum.elim_inr,X₁,Y₁,Z₁]

section Fill
variable {K : Type} [Fintype K]

/-- Every integral sum between the two bounds is attainable. -/
private lemma fill (l u : K → ℕ) (hl : ∀ k, l k ≤ u k) (n : ℕ)
    (hn : ∑ k, l k ≤ n) (hn' : n ≤ ∑ k, u k) :
    ∃ f : K → ℕ, (∀ k, l k ≤ f k ∧ f k ≤ u k) ∧ ∑ k, f k = n := by
  classical
  suffices ∀ s : Finset K, ∀ m : ℕ, ∑ k ∈ s, l k ≤ m → m ≤ ∑ k ∈ s, u k →
      ∃ f : K → ℕ, (∀ k, l k ≤ f k ∧ f k ≤ u k) ∧ ∑ k ∈ s, f k = m by
    exact this univ n hn hn'
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro m _ hm
    exact ⟨l,fun k => ⟨le_rfl,hl k⟩,by simpa using (Nat.eq_zero_of_le_zero (by simpa using hm : m ≤ 0)).symm⟩
  | @insert i s hi ih =>
    intro m hm hm'
    rw [sum_insert hi] at hm hm'
    have bound := sum_le_sum (s := s) (fun k _ => hl k)
    have li := hl i
    obtain ⟨f,hf,tot⟩ := ih (min (∑ k ∈ s, u k) (m - l i)) (by omega) (by omega)
    refine ⟨fun k => if k = i then m - ∑ j ∈ s, f j else f k,?_,?_⟩
    · intro k
      by_cases hk : k = i
      · subst k; simp only [↓reduceIte]; omega
      · simpa only [if_neg hk] using hf k
    · rw [sum_insert hi, if_pos rfl, sum_ite_of_false (fun k hk => show k ≠ i from fun e => hi (e ▸ hk))]
      omega

/-- Fill two families of intervals with prescribed totals subject to a joint
upper bound s. First spend the capacity where adding to y leaves all of z's
options intact. Beyond that threshold, each additional unit costs one unit of z. -/
private lemma fillTwo (s yl yu zl zu : K → ℕ) (m n : ℕ)
    (hy : ∀ k, yl k ≤ yu k) (hz : ∀ k, zl k ≤ zu k)
    (sy : ∀ k, yu k + zl k ≤ s k) (sz : ∀ k, zu k + yl k ≤ s k)
    (my : ∑ k, yl k ≤ m) (my' : m ≤ ∑ k, yu k)
    (nz : ∑ k, zl k ≤ n) (nz' : n ≤ ∑ k, zu k)
    (both : m + n ≤ ∑ k, min (s k) (yu k + zu k)) :
    ∃ y z : K → ℕ, ∑ k, y k = m ∧ ∑ k, z k = n ∧
      ∀ k, yl k ≤ y k ∧ y k ≤ yu k ∧ zl k ≤ z k ∧ z k ≤ zu k ∧ y k + z k ≤ s k := by
  let v := fun k => min (yu k) (s k - zu k)
  have vp (k) : yl k ≤ v k ∧ v k ≤ yu k := by
    have := hy k
    have := sz k
    unfold v
    omega
  have first : ∃ y : K → ℕ, (∀ k, yl k ≤ y k ∧ y k ≤ yu k) ∧ ∑ k, y k = m ∧
      n ≤ ∑ k, min (zu k) (s k - y k) := by
    by_cases hm : m ≤ ∑ k, v k
    · obtain ⟨y,h,tot⟩ := fill yl v (fun k => (vp k).1) m my hm
      refine ⟨y,fun k => ⟨(h k).1,(h k).2.trans (vp k).2⟩,tot,nz'.trans ?_⟩
      apply sum_le_sum
      intro k _
      have hk := (h k).2
      have := sz k
      unfold v at hk
      omega
    · obtain ⟨y,h,tot⟩ := fill v yu (fun k => (vp k).2) m (by omega) my'
      refine ⟨y,fun k => ⟨(vp k).1.trans (h k).1,(h k).2⟩,tot,?_⟩
      apply Nat.le_of_add_le_add_left (a := m)
      refine both.trans ?_
      rw [←tot,←sum_add_distrib]
      apply sum_le_sum
      intro k _
      have hk := h k
      unfold v at hk
      omega
  obtain ⟨y,h,tot,nb⟩ := first
  obtain ⟨z,hz',zt⟩ := fill zl (fun k => min (zu k) (s k - y k))
    (by intro k; have := sy k;have := hz k;have := h k;omega) n nz nb
  refine ⟨y,z,tot,zt,fun k => ?_⟩
  have := sy k
  have := h k
  have := hz' k
  omega

end Fill

private def area (a b c d : ℕ) := a*b + a*d + c*b

/-- Bounds from covering by rows or columns, or counting one or two
rectangles in full and covering the remainder by rows or columns. -/
private def bound (a b c d k : ℕ) :=
  min ((a+c)*k) (min ((b+d)*k) (min ((a+b)*k) (min (a*k + c*b) (min (b*k + a*d)
    (min (d*k + (a*b + c*b)) (min (c*k + (a*b + a*d))
      (min ((d+c)*k + a*b) (area a b c d))))))))

private def steps (a b c d i : ℕ) := bound a b c d (i+1) - bound a b c d i

private lemma bmono : Monotone (bound a b c d) := by
  intro i j h
  unfold bound
  repeat' first | apply min_le_min | apply Nat.add_le_add_right | exact Nat.mul_le_mul_left _ h | exact le_rfl

private lemma bfull (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {k : ℕ} (hk : area a b c d ≤ k) : bound a b c d k = area a b c d := by
  have h (m : ℕ) (hm : 0 < m) : area a b c d ≤ m*k :=
    hk.trans (by simpa using Nat.mul_le_mul_right k hm)
  apply le_antisymm
  · unfold bound
    repeat' first | exact le_rfl | apply le_trans (min_le_right _ _)
  · unfold bound
    simp only [le_min_iff]
    repeat' first | constructor | exact le_rfl | exact h _ (by omega) | exact le_trans (h _ (by omega)) (Nat.le_add_right _ _)

private lemma bsum (n : ℕ) : ∑ i ∈ range n, steps a b c d i = bound a b c d n := by
  unfold steps
  rw [sum_range_tsub bmono]
  simp [show bound a b c d 0 = 0 by simp [bound]]

private lemma anti : Antitone (steps a b c d) := by
  have aff (x y z : ℕ) (hx : x ≤ y) (hz : y ≤ z) (h : x + z ≤ y + y) : z - y ≤ y - x := by omega
  have mix {x y z u v w : ℕ} (h : x + z ≤ y + y) (g : u + w ≤ v + v) :
      min x u + min z w ≤ min y v + min y v := by omega
  apply antitone_nat_of_succ_le
  intro i
  apply aff _ _ _ (bmono (Nat.le_succ i)) (bmono (Nat.le_succ _))
  unfold bound
  repeat' apply mix
  all_goals try simp only [Nat.succ_eq_add_one]
  all_goals exact le_of_eq (by ring)

/-- Discrete conjugacy. Every line of slope r above the bound has
intercept at least the total excess of the increments over r. -/
private lemma excess (r t : ℕ) (h : ∀ k, bound a b c d k ≤ r*k + t) (n : ℕ) :
    ∑ i ∈ range n, (steps a b c d i - r) ≤ t := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : r ≤ steps a b c d n
    · rw [sum_tsub_distrib _ (fun i hi => hn.trans
        (anti (Nat.le_of_lt_succ (mem_range.mp hi)))), bsum,sum_const,card_range,smul_eq_mul,mul_comm]
      exact Nat.sub_le_iff_le_add.mpr (by simpa only [add_comm] using h (n+1))
    · rw [sum_range_succ,Nat.sub_eq_zero_of_le (le_of_not_ge hn),add_zero]
      exact ih

private lemma excessF (r t : ℕ) (h : ∀ k, bound a b c d k ≤ r*k + t) (n : ℕ) :
    ∑ i : Fin n, (steps a b c d i - r) ≤ t := by
  simpa only [← Fin.sum_univ_eq_sum_range] using excess r t h n

private lemma truncated (r t u : ℕ) (h : ∀ k, bound a b c d k ≤ r*k + t)
    (hu : u + t ≤ area a b c d) (hs : ∑ i : Fin (area a b c d), steps a b c d i = area a b c d) :
    u ≤ ∑ i : Fin (area a b c d), min (steps a b c d i) r := by
  have ha := excessF r t h (area a b c d)
  have eq : (∑ i : Fin (area a b c d), min (steps a b c d i) r) +
      (∑ i : Fin (area a b c d), (steps a b c d i - r)) = area a b c d := by
    rw [←sum_add_distrib]
    refine Eq.trans ?_ hs
    exact sum_congr rfl fun i _ => by omega
  omega

private lemma schedule (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∃ B : Fin (area a b c d) → Board a b c d, (∀ i j, ∑ k, (B k).x i j = 1) ∧
      (∀ i j, ∑ k, (B k).y i j = 1) ∧ (∀ i j, ∑ k, (B k).z i j = 1) ∧
      (∀ k, (B k).feasible 1) ∧ ∀ k, (B k).total = steps a b c d k := by
  let N := area a b c d
  let s := fun i : Fin N => steps a b c d i
  have hs : ∑ i, s i = area a b c d := by
    rw [Fin.sum_univ_eq_sum_range (steps a b c d) N,bsum]
    exact bfull ha hb hc hd le_rfl
  have cuts (k) : bound a b c d k ≤ (a+c)*k ∧ bound a b c d k ≤ (b+d)*k ∧
      bound a b c d k ≤ (a+b)*k ∧ bound a b c d k ≤ a*k+c*b ∧
      bound a b c d k ≤ b*k+a*d ∧ bound a b c d k ≤ d*k+(a*b+c*b) ∧
      bound a b c d k ≤ c*k+(a*b+a*d) ∧ bound a b c d k ≤ (d+c)*k + a*b := by
    unfold bound
    simp only [min_le_iff,le_refl,true_or,or_true,and_self]
  have small (i : Fin N) : s i ≤ a+c ∧ s i ≤ b+d ∧ s i ≤ a+b := by
    obtain ⟨h₁,h₂,h₃,_⟩ := cuts 1
    have h : s i ≤ bound a b c d 1 := le_trans (anti (Nat.zero_le _)) (Nat.sub_le _ _)
    simpa using And.intro (h.trans h₁) (And.intro (h.trans h₂) (h.trans h₃))
  have ymin : ∑ i, (s i - b) ≤ a*d := excessF b (a*d) (fun k => (cuts k).2.2.2.2.1) N
  have zmin : ∑ i, (s i - a) ≤ c*b := excessF a (c*b) (fun k => (cuts k).2.2.2.1) N
  have ymax : a*d ≤ ∑ i, min (s i) (min a d) := by
    refine truncated _ (a*b+c*b) _ ?_ (by unfold area;omega) hs
    intro k
    obtain ⟨_,_,_,p,_,q,_⟩ := cuts k
    rcases min_choice a d with h|h <;> rw [h] <;> omega
  have zmax : c*b ≤ ∑ i, min (s i) (min b c) := by
    refine truncated _ (a*b+a*d) _ ?_ (by unfold area;omega) hs
    intro k
    obtain ⟨_,_,_,_,p,_,q,_⟩ := cuts k
    rcases min_choice b c with h|h <;> rw [h] <;> omega
  have joint : a*d+c*b ≤ ∑ i, min (s i) (min (s i) (min a d) + min (s i) (min b c)) := by
    apply le_trans (b := ∑ i, min (s i) (min a d + min b c))
    · refine truncated _ (a*b) _ ?_ (by unfold area;omega) hs
      intro k
      obtain ⟨p,q,r,_,_,_,_,t⟩ := cuts k
      rcases min_choice a d with h|h <;> rcases min_choice b c with h'|h' <;> rw [h,h']
      · exact r.trans (Nat.le_add_right _ _)
      · exact p.trans (Nat.le_add_right _ _)
      · rw [add_comm d b]; exact q.trans (Nat.le_add_right _ _)
      · exact t
    · exact sum_le_sum fun i _ => by omega
  obtain ⟨y,z,hy,hz,h⟩ := fillTwo s (fun i => s i - b) (fun i => min (s i) (min a d))
    (fun i => s i - a) (fun i => min (s i) (min b c)) (a*d) (c*b)
    (by intro i;have := small i;omega) (by intro i;have := small i;omega)
    (by intro i;omega) (by intro i;omega) ymin ymax zmin zmax joint
  let x := fun i => s i - (y i + z i)
  have hx : ∑ i, x i = a*b := by
    unfold x
    rw [sum_tsub_distrib _ (fun i _ => (h i).2.2.2.2),sum_add_distrib,hy,hz,hs,area]
    omega
  obtain ⟨B,b₁,b₂,b₃,b₄,b₅⟩ := realize x y z hx hy hz
    (by intro i;have := h i;unfold x;omega) (by intro i;have := h i;omega)
    (by intro i;have := h i;unfold x;omega) (by intro i;have := h i;omega)
  refine ⟨B,b₁,b₂,b₃,b₄,fun i => ?_⟩
  rw [b₅]
  change x i + y i + z i = s i
  have := h i
  unfold x
  omega

private lemma upper (B : Board a b c d) (k : ℕ) (h : B.feasible k)
    (hx : ∀ i j, B.x i j ≤ 1) (hy : ∀ i j, B.y i j ≤ 1) (hz : ∀ i j, B.z i j ≤ 1) :
    B.total ≤ bound a b c d k := by
  have cap {m n : ℕ} (t : Fin m → Fin n → ℕ) (ht : ∀ i j, t i j ≤ 1) : mass t ≤ m*n := by
    simpa [mass] using sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => ht i j
  have hx' := cap _ hx
  have hy' := cap _ hy
  have hz' := cap _ hz
  obtain ⟨r,r',v,v'⟩ := h
  have r₁ : mass B.x + mass B.y ≤ a*k := by
    simpa [mass,sum_add_distrib] using sum_le_sum (s := univ) fun i _ => r i
  have r₂ : mass B.z ≤ c*k := by
    simpa [mass] using sum_le_sum (s := univ) fun i _ => r' i
  have v₁ : mass B.x + mass B.z ≤ b*k := by
    unfold mass
    rw [sum_comm,sum_comm (f := B.z)]
    simpa [sum_add_distrib] using sum_le_sum (s := univ) fun i _ => v i
  have v₂ : mass B.y ≤ d*k := by
    unfold mass
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) fun i _ => v' i
  simp only [Board.total,bound,area,le_min_iff,add_mul]
  omega

private abbrev Point (a b c d : ℕ) := Fin a × Fin b ⊕ Fin a × Fin d ⊕ Fin c × Fin b

private def row : Point a b c d → Fin a ⊕ Fin c
  | .inl p => .inl p.1
  | .inr (.inl p) => .inl p.1
  | .inr (.inr p) => .inr p.1

private def col : Point a b c d → Fin b ⊕ Fin d
  | .inl p => .inl p.2
  | .inr (.inl p) => .inr p.2
  | .inr (.inr p) => .inl p.2

private def Board.val (B : Board a b c d) : Point a b c d → ℕ
  | .inl p => B.x p.1 p.2
  | .inr (.inl p) => B.y p.1 p.2
  | .inr (.inr p) => B.z p.1 p.2

private lemma val_total (B : Board a b c d) : ∑ p, B.val p = B.total := by
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,Board.val,Board.total,mass,add_assoc]

private lemma rowSum {m n : ℕ} (i : Fin m) (t : Fin m → Fin n → ℕ) :
    (∑ r, ∑ j, if r = i then t r j else 0) = ∑ j, t i j := by
  rw [sum_comm]
  simp

private def limited {P Q : Type} [Fintype P] [DecidableEq Q] (r : P → Q) (f : P → ℕ) (k : ℕ) :=
  ∀ i, (∑ p, if r p = i then f p else 0) ≤ k

private lemma limits (B : Board a b c d) (k : ℕ) :
    B.feasible k ↔ limited row B.val k ∧ limited col B.val k := by
  simp only [Board.feasible,limited,Sum.forall,Fintype.sum_sum_type,Fintype.sum_prod_type,
    row,col,Board.val,Sum.inl.injEq, Sum.inr.injEq,reduceCtorEq,↓reduceIte,
    sum_const_zero,add_zero,zero_add,rowSum,sum_ite_eq',mem_univ,and_assoc]

private lemma readColor {K : Type} [Fintype K] [DecidableEq K] (f : K → ℕ)
    (hf : ∑ i, f i = 1) : ∃ i, ∀ j, f j = if i = j then 1 else 0 := by
  have h (i) : f i ≤ 1 := (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hf.le
  have ctr (i) : f i = if f i = 1 then 1 else 0 := by have := h i;split <;> omega
  have cc : (univ.filter fun i => f i = 1).card = 1 := by
    rw [card_filter]
    refine Eq.trans ?_ hf
    exact sum_congr rfl fun i _ => (ctr i).symm
  obtain ⟨i,hi⟩ := card_eq_one.mp cc
  refine ⟨i,fun j => ?_⟩
  have iff : f j = 1 ↔ i = j := by simpa [eq_comm] using Finset.ext_iff.mp hi j
  exact (ctr j).trans (if_congr iff rfl rfl)

section Graph
open SimpleGraph

variable {P Q V : Type} [Fintype P]

private noncomputable def ind (S : Set P) (p : P) : ℕ := by
  classical
  exact if p ∈ S then 1 else 0

private lemma ind_total (S : Set P) : ∑ p, ind S p = S.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  have h : S.toFinset = univ.filter (· ∈ S) := by ext; simp
  rw [h,card_filter]
  rfl

private lemma ind_limited [DecidableEq Q] (r : P → Q) (S : Set P) (k : ℕ) :
    limited r (ind S) k ↔ ∀ i, (S ∩ {p | r p = i}).ncard ≤ k := by
  classical
  apply forall_congr'
  intro i
  rw [←ind_total]
  suffices (∑ p, if r p = i then ind S p else 0) = ∑ p, ind (S ∩ {p | r p = i}) p by rw [this]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : r p = i <;> simp [ind,hp]

private lemma separated [DecidableEq Q] (r : P → Q) (S : Set P) (h : limited r (ind S) 1)
    {p q} (hp : p ∈ S) (hq : q ∈ S) (he : r p = r q) : p = q :=
  (Set.ncard_le_one (Set.toFinite _)).mp ((ind_limited r S 1).mp h (r q)) p ⟨hp,he⟩ q ⟨hq,rfl⟩

private lemma cover_limit (G : SimpleGraph V) (e : P ≃ V) [DecidableEq Q] (r : P → Q)
    (adj : ∀ p q, p ≠ q → r p = r q → G.Adj (e p) (e q))
    (k : ℕ) (f : Fin k → Set V) (hf : ∀ i, G.IsIndepSet (f i)) :
    limited r (ind (e ⁻¹' ⋃ i, f i)) k := by
  apply (ind_limited _ _ _).mpr
  intro j
  rw [Set.preimage_iUnion,Set.iUnion_inter]
  apply (Set.ncard_iUnion_le_of_fintype _).trans
  apply le_trans _ (show (∑ _ : Fin k, (1 : ℕ)) ≤ k by simp)
  refine sum_le_sum fun i _ => (Set.ncard_le_one (Set.toFinite _)).mpr ?_
  rintro p ⟨hp,hpj⟩ q ⟨hq,hqj⟩
  change r p = j at hpj
  change r q = j at hqj
  by_contra ne
  exact hf i hp hq (e.injective.ne ne) (adj p q ne (hpj.trans hqj.symm))

variable [Fintype V] (G : SimpleGraph V) (e : Point a b c d ≃ V)
    (adj : ∀ p q, G.Adj (e p) (e q) ↔ p ≠ q ∧ (row p = row q ∨ col p = col q))

include adj in
private lemma graph_upper (k : ℕ) (f : Fin k → Set V) (hf : ∀ i, G.IsIndepSet (f i)) :
    (⋃ i, f i).ncard ≤ bound a b c d k := by
  let w := ind (e ⁻¹' ⋃ i, f i)
  let B : Board a b c d := ⟨fun i j => w (.inl (i,j)),fun i j => w (.inr (.inl (i,j))),
    fun i j => w (.inr (.inr (i,j)))⟩
  have v : B.val = w := by funext p; rcases p with _|(_|_) <;> rfl
  have feas : B.feasible k := by
    rw [limits,v]
    exact ⟨cover_limit G e row (fun p q ne h => (adj p q).mpr ⟨ne,.inl h⟩) k f hf,
      cover_limit G e col (fun p q ne h => (adj p q).mpr ⟨ne,.inr h⟩) k f hf⟩
  have hw (p) : w p ≤ 1 := by unfold w ind; split <;> omega
  have h := upper B k feas (fun _ _ => hw _) (fun _ _ => hw _) (fun _ _ => hw _)
  rw [←val_total,v] at h
  change ∑ p, ind (⋃ i, f i) (e p) ≤ _ at h
  rwa [e.sum_comp,ind_total] at h

include adj in
private lemma graph_coloring (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    G.CDSColorable := by
  classical
  let N := area a b c d
  obtain ⟨B,hx,hy,hz,h,ht⟩ := schedule ha hb hc hd
  have choose (p) : ∃ i, ∀ j, (B j).val p = if i = j then 1 else 0 := by
    apply readColor (fun j => (B j).val p)
    rcases p with ⟨i,j⟩|(⟨i,j⟩|⟨i,j⟩)
    · exact hx i j
    · exact hy i j
    · exact hz i j
  choose paint hp using choose
  have indic (i) : (B i).val = ind {p | paint p = i} := by
    funext p
    by_cases hi : paint p = i <;> simp [hp,ind,hi]
  let C : G.Coloring ℕ := Coloring.mk (fun x => (paint (e.symm x)).val) (by
    intro x y xy eq
    obtain ⟨p,rfl⟩ := e.surjective x
    obtain ⟨q,rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply] at eq
    have pq : paint p = paint q := Fin.ext eq
    have m := (limits _ _).mp (h (paint q))
    rw [indic] at m
    obtain ⟨ne,r|r⟩ := (adj p q).mp xy
    · exact ne (separated row _ m.1 (p := p) (q := q) pq rfl r)
    · exact ne (separated col _ m.2 (p := p) (q := q) pq rfl r))
  have count (i : Fin N) : (C.colorClass i.val).ncard = steps a b c d i := by
    rw [←ind_total, ←e.sum_comp, ←ht i, ←val_total,indic]
    refine sum_congr rfl fun p _ => ?_
    have iff : e p ∈ C.colorClass i.val ↔ paint p = i := by
      change (paint (e.symm (e p))).val = i.val ↔ _
      rw [Equiv.symm_apply_apply,Fin.ext_iff]
    by_cases hpi : paint p = i <;> simp [ind,iff,hpi]
  have optimal (k : ℕ) : bound a b c d k ≤ ∑ i ∈ range k, (C.colorClass i).ncard := by
    have cut : bound a b c d k = bound a b c d (min k N) := by
      rcases le_total k N with le|le
      · rw [min_eq_left le]
      · rw [min_eq_right le,bfull ha hb hc hd le,bfull ha hb hc hd le_rfl]
    rw [cut,←bsum]
    apply le_trans _ (sum_le_sum_of_subset (range_mono (min_le_left k N)))
    exact le_of_eq (sum_congr rfl fun i hi => (count ⟨i,(mem_range.mp hi).trans_le (min_le_right _ _)⟩).symm)
  -- The first k colour classes are feasible in the defining supremum;
  -- the line bounds show no other k independent sets cover more cells.
  refine ⟨C,fun k => ?_⟩
  rw [Nat.Iio_eq_range]
  let sizes : Set ℕ := {n | ∃ f : Fin k → Set V, (∀ i, G.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n}
  have ub : ∀ n ∈ sizes, n ≤ bound a b c d k := by
    rintro n ⟨f,hf,rfl⟩
    exact graph_upper G e adj k f hf
  change _ = sSup sizes
  apply le_antisymm
  · apply le_csSup (show BddAbove sizes from ⟨bound a b c d k,fun n hn => ub n hn⟩)
    refine ⟨fun i => C.colorClass i.val,fun i => C.isIndepSet_colorClass _,?_⟩
    rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (by
      intro i j hij
      exact Set.disjoint_left.mpr fun x hx hy => hij (Fin.ext (hx.symm.trans hy)))]
    rw [finsum_eq_sum_of_fintype]
    exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k
  · exact (csSup_le (s := sizes) ⟨0,fun _ => ∅,by simp⟩ ub).trans (optimal k)

end Graph

private def idx {m n : ℕ} : Fin m ⊕ Fin n → ℕ
  | .inl i => i.val
  | .inr i => m + i.val

private lemma idx_inj {m n : ℕ} : Function.Injective (idx (m := m) (n := n)) := by
  rintro (i|i) (j|j) h <;> simp only [idx] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private lemma rc_inj {p q : Point a b c d} (r : row p = row q) (s : col p = col q) : p = q := by
  rcases p with ⟨i,j⟩|(⟨i,j⟩|⟨i,j⟩) <;> rcases q with ⟨k,l⟩|(⟨k,l⟩|⟨k,l⟩) <;>
    simp [row,col] at r s ⊢ <;> exact ⟨r,s⟩

private lemma diagram (μ : YoungDiagram) (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (height : μ.colLen 0 = a+c)
    (top : ∀ i, i < a → μ.rowLen i = b+d)
    (bottom : ∀ i, a ≤ i → i < a+c → μ.rowLen i = b) :
    μ.toSimpleGraph.CDSColorable := by
  have valid (p : Point a b c d) : (idx (row p),idx (col p)) ∈ μ := by
    apply YoungDiagram.mem_iff_lt_rowLen.mpr
    rcases p with ⟨i,j⟩|(⟨i,j⟩|⟨i,j⟩) <;> simp only [idx,row,col]
    · rw [top i i.isLt]; omega
    · rw [top i i.isLt]; omega
    · rw [bottom _ (by omega) (by omega)]; omega
  let f : Point a b c d → μ.Cell := fun p => ⟨_,valid p⟩
  have inj : Function.Injective f := by
    intro p q h
    have eq : (idx (row p),idx (col p)) = (idx (row q),idx (col q)) := congrArg Subtype.val h
    exact rc_inj (idx_inj (congrArg Prod.fst eq)) (idx_inj (congrArg Prod.snd eq))
  have sur : Function.Surjective f := by
    rintro ⟨⟨i,j⟩,mem⟩
    have hi : i < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
      (μ.up_left_mem (le_refl i) (Nat.zero_le j) mem)
    have hj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp mem
    by_cases h : i < a
    · rw [top i h] at hj
      by_cases g : j < b
      · exact ⟨.inl (⟨i,h⟩,⟨j,g⟩),rfl⟩
      · refine ⟨.inr (.inl (⟨i,h⟩,⟨j-b,by omega⟩)),Subtype.ext ?_⟩
        exact Prod.ext rfl (Nat.add_sub_of_le (by omega : b ≤ j))
    · rw [bottom i (by omega) (by omega)] at hj
      refine ⟨.inr (.inr (⟨i-a,by omega⟩,⟨j,hj⟩)),Subtype.ext ?_⟩
      exact Prod.ext (Nat.add_sub_of_le (by omega : a ≤ i)) rfl
  let e := Equiv.ofBijective f ⟨inj,sur⟩
  refine graph_coloring _ e ?_ ha hb hc hd
  intro p q
  change (e p ≠ e q ∧ ((idx (row p) = idx (row q) ∨ idx (col p) = idx (col q)) ∨
    (idx (row q) = idx (row p) ∨ idx (col q) = idx (col p)))) ↔ _
  rw [e.injective.ne_iff,idx_inj.eq_iff,idx_inj.eq_iff,idx_inj.eq_iff,idx_inj.eq_iff]
  grind

end TwoRows

theorem OMA.solution : OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1.H1 := by
  intro μ a block tail
  obtain ⟨a₂,_,ha,hb,hw,top⟩ := block
  apply TwoRows.diagram μ a (μ.rowLen a) (μ.colLen 0 - a) (μ.rowLen 0 - μ.rowLen a)
    (by omega) hb (by omega) (by omega) (by omega)
  · intro i h
    rw [top i h]
    omega
  · intro i h h'
    exact tail i h (by omega)
