import OMAReductions.R_oeis_a257885_R1_H1_R1

-- Credit: @para1lel

open OMA.S_oeis_a257885 OMA.R_oeis_a257885_R1

noncomputable def vertexNext (a d : ℤ) (v : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, x a d n = (v : ℤ) then (x a d (h.choose + 1)).toNat else 0

lemma vertexNext_at (a d : ℤ) (ha : 0 ≤ a) (n : ℕ) (v : ℕ) (hv : 0 < v)
    (h : x a d n = (v : ℤ)) : (vertexNext a d v : ℤ) = x a d (n + 1) := by
  classical
  have hit := positive_vertex_hit a d (v : ℤ) ha (by exact_mod_cast hv)
  have index_eq := x_injective a d (hit.choose_spec.trans h.symm)
  unfold vertexNext
  rw [dif_pos hit, index_eq, Int.toNat_of_nonneg (x_succ_pos a d n).le]

lemma vertexNext_pos (a d : ℤ) (ha : 0 ≤ a) : ∀ v, 0 < v → 0 < vertexNext a d v := by
  intro v hv
  obtain ⟨n, hn⟩ := positive_vertex_hit a d (v : ℤ) ha (by exact_mod_cast hv)
  have hs := vertexNext_at a d ha n v hv hn
  have hp := x_succ_pos a d n
  omega

lemma vertexNext_injOn (a d : ℤ) (ha : 0 ≤ a) :
    Set.InjOn (vertexNext a d) (Set.Ioi 0) := by
  intro u hu v hv heq
  obtain ⟨m, hm⟩ := positive_vertex_hit a d (u : ℤ) ha (by exact_mod_cast hu)
  obtain ⟨n, hn⟩ := positive_vertex_hit a d (v : ℤ) ha (by exact_mod_cast hv)
  have hs : x a d (m + 1) = x a d (n + 1) := by
    rw [← vertexNext_at a d ha m u hu hm, ← vertexNext_at a d ha n v hv hn, heq]
  have index_eq : m = n := Nat.succ.inj (x_injective a d hs)
  rw [index_eq] at hm
  exact_mod_cast hm.symm.trans hn

lemma vertexNext_ne (a d : ℤ) (ha : 0 ≤ a) : ∀ v, 0 < v → vertexNext a d v ≠ v := by
  intro v hv heq
  obtain ⟨n, hn⟩ := positive_vertex_hit a d (v : ℤ) ha (by exact_mod_cast hv)
  have hs := vertexNext_at a d ha n v hv hn
  rw [heq, ← hn] at hs
  exact (future_ne a d (Nat.lt_succ_self n)).1 hs

lemma vertexNext_descentLength_injOn (a d : ℤ) (ha : 0 ≤ a) :
    Set.InjOn (fun v => v - vertexNext a d v) {v | 0 < v ∧ vertexNext a d v < v} := by
  intro u hu v hv heq
  obtain ⟨m, hm⟩ := positive_vertex_hit a d (u : ℤ) ha (by exact_mod_cast hu.1)
  obtain ⟨n, hn⟩ := positive_vertex_hit a d (v : ℤ) ha (by exact_mod_cast hv.1)
  have hsu := vertexNext_at a d ha m u hu.1 hm
  have hsv := vertexNext_at a d ha n v hv.1 hn
  have hdu := difference_eq a d m
  have hdv := difference_eq a d n
  have hlength : ((u - vertexNext a d u : ℕ) : ℤ) = (v - vertexNext a d v : ℕ) :=
    congrArg (fun k : ℕ => (k : ℤ)) heq
  rw [Nat.cast_sub hu.2.le, Nat.cast_sub hv.2.le] at hlength
  have hd : y a d (m + 1) = y a d (n + 1) := by omega
  have index_eq : m = n := Nat.succ.inj (y_injective a d hd)
  rw [index_eq] at hm
  exact_mod_cast hm.symm.trans hn

open OMA.S_oeis_a257885 OMA.R_oeis_a257885_R1

theorem paired_descent_of_missing_signs (a d t : ℤ) (ht : 0 < t)
    (hp : ∀ i, y a d i ≠ t) (hm : ∀ i, y a d i ≠ -t)
    (n : ℕ) (hn : 0 < x a d n) (hj : t < y a d (n+1)) :
    ∃ j < n, x a d j = x a d n + t ∧ y a d (j+1) < -t := by
  have he := difference_eq a d n
  have hblock : ∃ j ≤ n, x a d j = x a d n + t := by
    by_contra! hf
    have h := greedy_le a d n (x a d n+t) (by omega) hf (fun i _ => by simpa using hp i)
    omega
  obtain ⟨j, hle, hval⟩ := hblock
  have hlt : j < n := by
    obtain h | rfl := lt_or_eq_of_le hle
    · exact h
    · omega
  have hfree (i : ℕ) (hi : i ≤ j) : x a d i ≠ x a d n := by
    intro heq
    have := x_injective a d heq
    omega
  have hstep := greedy_le a d j (x a d n) hn hfree (fun i _ => by
    rw [hval, show x a d n - (x a d n + t) = -t by omega]
    exact hm i)
  have hjump := difference_eq a d j
  have := hm (j+1)
  exact ⟨j, hlt, hval, by omega⟩

lemma paired_ascent_bound (s : ℕ → ℕ) (t L : ℕ)
    (hp : ∀ v, L < v → v < s v → s (v + t) < v + t) :
    ∀ X : ℕ, 2 * ((Finset.Icc 1 X).filter fun v => v < s v).card ≤ X + (2 * L + t) := by
  intro X
  let large := (Finset.Icc 1 X).filter fun v => L < v ∧ v < s v
  let paired := large.image fun v => v + t
  have mem_large {v : ℕ} (hv : v ∈ large) : (1 ≤ v ∧ v ≤ X) ∧ L < v ∧ v < s v :=
    Finset.mem_filter.mp hv |>.imp Finset.mem_Icc.mp id
  have hdisjoint : Disjoint large paired := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hv'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv'
    exact (Nat.lt_asymm (mem_large hv).2.2) (hp u (mem_large hu).2.1 (mem_large hu).2.2)
  have hsubset : large ∪ paired ⊆ Finset.Icc 1 (X + t) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · have bounds := (mem_large hv).1
      exact Finset.mem_Icc.mpr ⟨bounds.1, by omega⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      have bounds := (mem_large hu).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hpaired : paired.card = large.card :=
    Finset.card_image_of_injective large (by
      intro a b hab
      exact Nat.add_right_cancel hab)
  have hlarge : 2 * large.card ≤ X + t := by
    have hcard := Finset.card_le_card hsubset
    rw [Finset.card_union_of_disjoint hdisjoint, hpaired, Nat.card_Icc] at hcard
    omega
  have hall : ((Finset.Icc 1 X).filter fun v => v < s v).card ≤ large.card + L := by
    have hcover : (Finset.Icc 1 X).filter (fun v => v < s v) ⊆ large ∪ Finset.Icc 1 L := by
      intro v hv
      obtain ⟨hinterval, hascent⟩ := Finset.mem_filter.mp hv
      by_cases hlarge : L < v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hinterval, hlarge, hascent⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hinterval).1,
          Nat.le_of_not_gt hlarge⟩)
    have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc] at hcard
    omega
  omega

open Finset

/-- A lower bound on each element in terms of its rank bounds the sum. -/
lemma rank_sum_bound (s : Finset ℕ) (w c : ℕ)
    (hr : ∀ x ∈ s, w * (s.filter (· ≤ x)).card ≤ x + c) :
    w * s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, x + 2*c*s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => Nat.lt_irrefl _ (ha a h)
    have hl : (insert a s).filter (· ≤ a) = insert a s :=
      filter_eq_self.mpr (fun x hx => by rcases mem_insert.mp hx with rfl | h; exacts [le_rfl, (ha _ h).le])
    have hlast := hr a (mem_insert_self ..)
    rw [hl, card_insert_of_notMem hn] at hlast
    have hs := ih (fun x hx => by
      have h := hr x (mem_insert_of_mem hx)
      simpa [Finset.filter_insert, not_le.mpr (ha x hx)] using h)
    rw [card_insert_of_notMem hn, sum_insert hn]
    nlinarith

lemma positive_sum_bound (s : Finset ℕ) (h : ∀ x ∈ s, 0 < x) :
    s.card * (s.card+1) ≤ 2 * ∑ x ∈ s, x := by
  have H := rank_sum_bound s 1 0 (fun x _ => by
    have sub : s.filter (· ≤ x) ⊆ Icc 1 x := by
      intro y hy
      obtain ⟨hy, hle⟩ := mem_filter.mp hy
      exact mem_Icc.mpr ⟨h y hy, hle⟩
    simpa using card_le_card sub)
  simpa using H

lemma infinite_ascents (s : ℕ → ℕ) (hpos : ∀ v, 0 < v → 0 < s v)
    (hinj : Set.InjOn s (Set.Ioi 0)) (hne : ∀ v, 0 < v → s v ≠ v) :
    {v : ℕ | 0 < v ∧ v < s v}.Infinite := by
  classical
  by_contra h
  obtain ⟨N, hN⟩ := (Set.not_infinite.mp h).bddAbove
  obtain ⟨B, hB⟩ := ((Set.finite_Icc (1 : ℕ) N).image s).bddAbove
  let X := max N B
  have closed (Y : ℕ) (hY : X ≤ Y) : Set.MapsTo s (Set.Icc 1 Y) (Set.Icc 1 Y) := by
    intro v hv
    have hp : 0 < v := hv.1
    refine ⟨hpos v hp, ?_⟩
    by_cases hle : v ≤ N
    · exact (hB ⟨v, ⟨hv.1, hle⟩, rfl⟩).trans ((le_max_right N B).trans hY)
    · have hs : s v ≤ v := le_of_not_gt fun ha => hle (hN ⟨hp, ha⟩)
      exact hs.trans hv.2
  let A := Set.Icc (1 : ℕ) X
  let := (Set.finite_Icc (1 : ℕ) X).fintype
  let f : A → A := fun v => ⟨s v, closed X le_rfl v.property⟩
  have hf : Function.Injective f := by
    intro u v he
    exact Subtype.ext (hinj u.property.1 v.property.1 (congrArg Subtype.val he))
  have hsurj := Finite.surjective_of_injective hf
  have hnext : s (X + 1) ∈ Set.Icc 1 (X + 1) :=
    closed (X + 1) (Nat.le_succ X) ⟨Nat.succ_pos X, le_rfl⟩
  have hmem : s (X + 1) ∈ A :=
    ⟨hnext.1, Nat.lt_succ_iff.mp (lt_of_le_of_ne hnext.2 (hne (X + 1) (Nat.succ_pos X)))⟩
  obtain ⟨v, hv⟩ := hsurj ⟨s (X + 1), hmem⟩
  have he : (v : ℕ) = X + 1 :=
    hinj v.property.1 (Nat.succ_pos X) (congrArg Subtype.val hv)
  have hle : (v : ℕ) ≤ X := v.property.2
  rw [he] at hle
  exact (Nat.not_succ_le_self X) hle

lemma ascent_excess (s : ℕ → ℕ) (hpos : ∀ v, 0 < v → 0 < s v)
    (hinj : Set.InjOn s (Set.Ioi 0)) (hne : ∀ v, 0 < v → s v ≠ v)
    (hlen : Set.InjOn (fun v => v - s v) {v | 0 < v ∧ s v < v}) (C : ℕ) :
    ∃ X : ℕ, X + C < 2 * ((Finset.Icc 1 X).filter fun v => v < s v).card := by
  classical
  by_contra! hb
  obtain ⟨F, hF, hcF⟩ := (infinite_ascents s hpos hinj hne).exists_subset_card_eq C
  let E := F.image s
  have hE : E.card = C := (card_image_of_injOn (hinj.mono (fun x hx => (hF hx).1))).trans hcF
  let X := 2*(∑ x ∈ E, x) + 2*C*C + 1
  let P := (Icc 1 X).filter fun v => v < s v
  let Q := (Icc 1 X) \ P
  have hu : Q ∪ P = Icc 1 X := sdiff_union_of_subset (filter_subset ..)
  have hd : Disjoint Q P := disjoint_sdiff_self_left
  have hc : Q.card + P.card = X := by rw [←card_union_of_disjoint hd, hu]; simp
  have hs : 2*((∑ x ∈ P, x)+(∑ x ∈ Q, x)) = X*(X+1) := by
    rw [add_comm, ←sum_union hd, hu]
    have tri (n : ℕ) : 2*(∑ x ∈ Icc 1 n, x) = n*(n+1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]; nlinarith
    exact tri X
  have hP := rank_sum_bound P 2 C (fun x _ => by
    apply le_trans _ (hb x)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro y hy
    obtain ⟨hpy, hxy⟩ := mem_filter.mp hy
    obtain ⟨hi, hsy⟩ := mem_filter.mp hpy
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hxy⟩,hsy⟩)
  have hQ (v : ℕ) (hv : v ∈ Q) : 0 < v ∧ s v < v := by
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    have hp := (mem_Icc.mp hv).1
    have := hne v hp
    exact ⟨hp, by by_contra! h; exact hn (mem_filter.mpr ⟨hv,by omega⟩)⟩
  have hsi : Set.InjOn s (Q : Set ℕ) := hinj.mono (fun v hv => (hQ v hv).1)
  have hli : Set.InjOn (fun v => v - s v) (Q : Set ℕ) := hlen.mono (fun v hv => hQ v hv)
  have hdis : Disjoint (Q.image s) E := by
    apply disjoint_left.mpr
    intro z h1 h2
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h1
    obtain ⟨u,hu,he⟩ := mem_image.mp h2
    obtain rfl := hinj (hF hu).1 (hQ v hv).1 he
    exact lt_asymm (hF hu).2 (hQ u hv).2
  have hS := positive_sum_bound (Q.image s ∪ E) (fun x hx => by
    rcases mem_union.mp hx with h | h
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h; exact hpos _ (hQ _ hv).1
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h; exact hpos _ (hF hv).1)
  rw [card_union_of_disjoint hdis, card_image_of_injOn hsi, hE, sum_union hdis, sum_image (fun _ hv _ hu he => hsi hv hu he)] at hS
  have hL := positive_sum_bound (Q.image fun v => v - s v) (fun x hx => by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx; exact Nat.sub_pos_of_lt (hQ _ hv).2)
  rw [card_image_of_injOn hli, sum_image (fun _ hv _ hu he => hli hv hu he)] at hL
  have hsplit : (∑ v ∈ Q, (v - s v)) + (∑ v ∈ Q, s v) = ∑ v ∈ Q, v := by
    rw [←sum_add_distrib]; apply sum_congr rfl; intro v hv; exact Nat.sub_add_cancel (hQ v hv).2.le
  have hpc := hb X
  change 2*P.card ≤ X+C at hpc
  have hbig : 2*(∑ x ∈ E, x) + 2*C*C < X := by dsimp [X]; omega
  have hpq : P.card ≤ Q.card + C := by omega
  have hsq : 2*P.card*Q.card ≤ P.card^2 + Q.card^2 := by nlinarith [sq_nonneg ((P.card:ℤ)-(Q.card:ℤ))]
  have hcprod := Nat.mul_le_mul_left (2*C) hpq
  rw [←hc] at hs
  nlinarith
lemma large_pairs (a d : ℤ) (ha : 0 ≤ a) (t : ℕ) (ht : 0 < t)
    (hp : ∀ i, y a d i ≠ (t : ℤ)) (hm : ∀ i, y a d i ≠ -(t : ℤ)) :
    ∃ L : ℕ, ∀ v : ℕ, L < v → v < vertexNext a d v →
      vertexNext a d (v + t) < v + t := by
  obtain ⟨k, hk⟩ := ((Set.finite_Icc (1 : ℤ) (t : ℤ)).preimage (y_injective a d).injOn).bddAbove
  obtain ⟨L, hL⟩ := ((Set.finite_Iic k).image fun n => (x a d n).toNat).bddAbove
  refine ⟨L, ?_⟩
  intro v hvL hvnext
  have hv : 0 < v := by omega
  have hv' : (0 : ℤ) < v := by exact_mod_cast hv
  obtain ⟨n, hn⟩ := positive_vertex_hit a d (v : ℤ) ha hv'
  have hlate : k < n := by
    by_contra! h
    apply hvL.not_ge
    apply hL
    exact ⟨n, h, by simp [hn]⟩
  have hnext := vertexNext_at a d ha n v hv hn
  have hd := difference_eq a d n
  have hstep : 1 ≤ y a d (n + 1) := by omega
  have hlarge : (t : ℤ) < y a d (n + 1) := by
    by_contra! h
    have hi : n + 1 ≤ k := hk (show y a d (n + 1) ∈ Set.Icc 1 (t : ℤ) from ⟨hstep, h⟩)
    omega
  obtain ⟨j, _, hj, hjump⟩ := paired_descent_of_missing_signs a d (t : ℤ)
    (by exact_mod_cast ht) hp hm n (hn ▸ hv') hlarge
  have hj' : x a d j = ((v + t : ℕ) : ℤ) := by simpa [hn] using hj
  have hpaired := vertexNext_at a d ha j (v + t) (by omega) hj'
  have hd' := difference_eq a d j
  omega

-- The counting argument adapts Floros, arXiv:2610.15860, Lemma 1. Here opposite
-- steps may have equal magnitude, so we count only descent lengths and reserve
-- finitely many ascent successors to obtain the strict excess.
theorem magnitude_coverage (a d t : ℤ) (ha : 0 ≤ a) (ht : 0 < t) :
    ∃ i, y a d i = t ∨ y a d i = -t := by
  by_contra! h
  have htcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht.le
  obtain ⟨L, hL⟩ := large_pairs a d ha t.toNat (by omega)
    (fun i => by simpa [htcast] using (h i).1) (fun i => by simpa [htcast] using (h i).2)
  obtain ⟨X, hx⟩ := ascent_excess (vertexNext a d) (vertexNext_pos a d ha) (vertexNext_injOn a d ha)
    (vertexNext_ne a d ha) (vertexNext_descentLength_injOn a d ha) (2*L+t.toNat)
  exact (Nat.not_lt_of_ge (paired_ascent_bound _ _ _ hL X)) hx

theorem OMA.solution : OMA.R_oeis_a257885_R1_H1_R1.H1 :=
  fun a d t ha _ ht => magnitude_coverage a d t ha ht
