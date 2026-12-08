import OMAReductions.R_mo_491521_R3_H2_R1

-- Step mo-491521.R3.H2.R1.H1: hypothesis H1 of reduction mo-491521.R3.H2.R1
-- Credit: @para1lel
-- H1 := ∀ (m k r s : ℕ),k = 2 → k ≤ 2*r+1 → 2*r+4 ≤ m+3 → m+3 ≤ (k+2*r-2)*(r+1-k/2+1) → m+3 < 3*r → m+3=2*r+s+2 → 2 ≤ s →   ∀ z : Fin (m+3) → Fin 2, jumps z+2 < k+2*r →   let bit (i : ℕ) : Fin 2 := if p : i < m+3 then z ⟨i,p⟩ else 0   let L:=r+1-k/2+2   (¬ ∃ a : ℕ, a+L ≤ m+3 ∧ ∀ j : ℕ, j < L → bit (a+j)=bit a) →   let C:=Nat.choose   let allowance (N k r : ℕ) := ∑ l ∈ range (k/2),C (N-r-2) l*     (C (r+1) (l+1)+2*∑ j ∈ range (k-(2*l+2)),C (r+1) (l+2+j))   let covered (N k r J : ℕ) := let q:=J+(J+(k-1))%2     (∃ u : ℕ, u<r ∧ r<q ∧ q+2*u+1=k+2*r ∧     (∑ j ∈ range (u+1), ∑ e ∈ Icc (r-u+j) r, ∑ a ∈ Icc (r-u+j) e,       let A:=C (e-1) (a-1)       let B:=C (q+j-e-1) (a-1)       C (N-q) j*(if j=0 then A*C (q+j-e) a+C e a*B else 2*A*B)) ≤ allowance N k r) ∨ (∑ t ∈ range N,min       (if t=0 then 1 else ∑ w ∈ range r,         (C w (t/2)*C (N-1-w-1) ((t-1)/2)+C (N-1-w-1) (t/2)*C w ((t-1)/2)))       (∑ a ∈ range (J+1),∑ b ∈ range (N-1-J+1),         C J a*C (N-1-J) b*(if a+b=t ∧ J-a+b≤k-1 then 1 else 0))) ≤ allowance N k r   (¬ covered (m+3) k r (jumps z)) →   (∑ e ∈ range (r+1), (m+3).choose e) ≤ allowance (m+3) k r +     (univ.filter (fun x : Fin (m+3) → Fin 2 => k ≤ jumps x ∧ hammingDist x z ≤ r)).card +     (univ.filter (fun x : Fin (m+3) → Fin 2 =>       (jumps x = k ∧ hammingDist x z = r+1) ∧ x 0 = 1)).card

open Finset

private theorem finTwo_eq_of_two_ne {a b c : Fin 2} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private theorem hammingShell_card {N : ℕ} (z : Fin N → Fin 2) (e : ℕ) :
    ((univ : Finset (Fin N → Fin 2)).filter fun x => hammingDist x z = e).card = N.choose e := by
  classical
  have hcard : ((univ : Finset (Fin N)).powersetCard e).card = N.choose e := by simp
  rw [← hcard]
  refine card_bij (fun x _ => univ.filter fun i => x i ≠ z i) ?_ ?_ ?_
  · intro x hx
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2⟩
  · intro x _ y _ hxy
    funext i
    have hmem : x i ≠ z i ↔ y i ≠ z i := by
      simpa only [mem_filter, mem_univ, true_and] using
        (show i ∈ (univ.filter fun j => x j ≠ z j) ↔ i ∈ (univ.filter fun j => y j ≠ z j) by rw [hxy])
    by_cases h : x i = z i
    · exact h.trans (not_not.mp (fun hy => (hmem.mpr hy) h)).symm
    · exact finTwo_eq_of_two_ne h (hmem.mp h)
  · intro t ht
    let x : Fin N → Fin 2 := fun i => if i ∈ t then (if z i = 0 then 1 else 0) else z i
    have hx : univ.filter (fun i => x i ≠ z i) = t := by
      ext i
      simp only [mem_filter, mem_univ, true_and, x]
      by_cases hi : i ∈ t
      · by_cases hz : z i = 0 <;> simp [hi, hz, ne_comm]
      · simp [hi]
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, hx⟩
    simpa only [hammingDist, hx] using (mem_powersetCard.mp ht).2

private theorem hammingBall_card {N : ℕ} (z : Fin N → Fin 2) (r : ℕ) :
    ((univ : Finset (Fin N → Fin 2)).filter fun x => hammingDist x z ≤ r).card =
      ∑ e ∈ range (r + 1), N.choose e := by
  calc
    _ = ∑ e ∈ range (r+1), ((univ : Finset (Fin N → Fin 2)).filter fun x => hammingDist x z = e).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      congr 1
      ext x
      simp
    _ = _ := by simp_rw [hammingShell_card]

private theorem hammingBall_split {N : ℕ} (z : Fin N → Fin 2) (r : ℕ)
    (jump : (Fin N → Fin 2) → ℕ) :
    (∑ e ∈ range (r + 1), N.choose e) =
      (univ.filter fun x => jump x < 2 ∧ hammingDist x z ≤ r).card +
      (univ.filter fun x => 2 ≤ jump x ∧ hammingDist x z ≤ r).card := by
  rw [← hammingBall_card z]
  simpa only [filter_filter, not_lt, and_comm] using
    (card_filter_add_card_filter_not
      (s := univ.filter fun x => hammingDist x z ≤ r) (fun x => jump x < 2)).symm

private theorem walk_down_cross {N : ℕ} {w : ℕ → ℤ}
    (hstep : ∀ i < N, w (i + 1) = w i + 1 ∨ w (i + 1) = w i - 1)
    {a b : ℕ} {k : ℤ} (hab : a ≤ b) (hbN : b ≤ N)
    (ha : k < w a) (hb : w b ≤ k) :
    ∃ i, a ≤ i ∧ i < b ∧ w i = k + 1 ∧ w (i + 1) = k := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    omega
  | succ b ih =>
    have hab' : a ≤ b := by
      by_contra! h
      have : a = b + 1 := by omega
      subst a
      omega
    by_cases h : w b ≤ k
    · obtain ⟨i, hai, hib, hi, hi'⟩ := ih hab' (by omega) h
      exact ⟨i, hai, by omega, hi, hi'⟩
    · have hs := hstep b (by omega)
      exact ⟨b, hab', by omega, by omega, by omega⟩

private theorem walk_strict_cross {N : ℕ} {w : ℕ → ℤ}
    (hstep : ∀ i < N, w (i + 1) = w i + 1 ∨ w (i + 1) = w i - 1)
    {a b : ℕ} {k : ℤ} (hab : a ≤ b) (hbN : b ≤ N)
    (hk : w a < k ∧ k < w b ∨ w b < k ∧ k < w a) :
    ∃ t, a < t ∧ t < b ∧ w t = k := by
  rcases hk with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · have hnstep : ∀ i < N, (-w (i + 1)) = -w i + 1 ∨ (-w (i + 1)) = -w i - 1 := by
      intro i hi
      have hs := hstep i hi
      omega
    obtain ⟨i, hai, hib, _, hi⟩ :=
      walk_down_cross (w := fun t => -w t) (k := -k) hnstep hab hbN
        (by omega) (by omega)
    change -w (i + 1) = -k at hi
    refine ⟨i + 1, by omega, ?_, by omega⟩
    by_contra! h
    have he : i + 1 = b := by omega
    rw [he] at hi
    omega
  · obtain ⟨i, hai, hib, _, hi⟩ := walk_down_cross hstep hab hbN ha (by omega)
    refine ⟨i + 1, by omega, ?_, hi⟩
    by_contra! h
    have he : i + 1 = b := by omega
    rw [he] at hi
    omega

private theorem walkTail_le_shell {N r : ℕ} (hNr : 2 * r + 4 ≤ N) (w : ℕ → ℤ)
    (hend : w N = (N : ℤ) - w 0)
    (hstep : ∀ i < N, w (i + 1) = w i + 1 ∨ w (i + 1) = w i - 1)
    (hdown : ((Finset.range N).filter fun i => w (i + 1) = w i - 1).card = (w 0).toNat)
    (h0 : 0 ≤ w 0) :
    ((Finset.range N).filter fun i => w i ≤ (r : ℤ) ∨ (N : ℤ) - r ≤ w i).card ≤
      r + 1 + (((Finset.Ico 1 N) ×ˢ (Finset.Ico 1 N)).filter fun ab =>
        ab.1 < ab.2 ∧ w ab.2 - w ab.1 = (r : ℤ) + 1 - w 0).card := by
  classical
  let d : ℤ := (r : ℤ) + 1 - w 0
  let T := (Finset.range N).filter fun i => w i ≤ (r : ℤ) ∨ (N : ℤ) - r ≤ w i
  let P := ((Finset.Ico 1 N) ×ˢ (Finset.Ico 1 N)).filter fun ab =>
    ab.1 < ab.2 ∧ w ab.2 - w ab.1 = d
  change T.card ≤ r + 1 + P.card
  have hddef : d = (r : ℤ) + 1 - w 0 := rfl
  have tail_mem {i : ℕ} : i ∈ T ↔ i < N ∧ (w i ≤ (r : ℤ) ∨ (N : ℤ) - r ≤ w i) := by
    simp [T]
  have pair_mem {a b : ℕ} (ha : 1 ≤ a) (hb : b < N) (hab : a < b)
      (hw : w b - w a = d) : (a, b) ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨⟨ha, by omega⟩, ⟨by omega, hb⟩⟩, hab, hw⟩
  by_cases hd : d = 0
  · have interior {i : ℕ} (hi : i ∈ T) : 1 ≤ i ∧ i < N := by
      obtain ⟨hiN, hw⟩ := tail_mem.mp hi
      refine ⟨?_, hiN⟩
      by_contra! hz
      have : i = 0 := by omega
      subst i
      omega
    let repeated (i : ℕ) : Prop := ∃ j ∈ T, j < i ∧ w j = w i
    let R := T.filter repeated
    let F := T.filter fun i => ¬ repeated i
    have hpartition : R.card + F.card = T.card := Finset.card_filter_add_card_filter_not repeated
    have hR : R.card ≤ P.card := by
      apply Finset.card_le_card_of_surjOn Prod.snd
      intro i hi
      obtain ⟨hiT, j, hjT, hji, hw⟩ := Finset.mem_filter.mp hi
      exact ⟨(j, i), pair_mem (interior hjT).1 (interior hiT).2 hji (by omega), rfl⟩
    have hF : F.card ≤ (F.image w).card := by
      apply (Finset.card_image_iff.mpr ?_).ge
      intro i hi j hj hw
      obtain ⟨hiT, hiF⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjT, hjF⟩ := Finset.mem_filter.mp hj
      rcases lt_trichotomy i j with h | h | h
      · exact (hjF ⟨i, hiT, h, hw⟩).elim
      · exact h
      · exact (hiF ⟨j, hjT, h, hw.symm⟩).elim
    let D := (Finset.range N).filter fun i => w (i + 1) = w i - 1
    -- For low levels use the arrival height of a down step, and for high levels its departure height.
    let downLevel (i : ℕ) : ℤ := if w i ≤ (r : ℤ) + 1 then w i - 1 else w i
    have hD : (F.image w).card ≤ D.card := by
      apply Finset.card_le_card_of_surjOn downLevel
      intro k hk
      obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨ht, htF⟩ := Finset.mem_filter.mp htF
      obtain ⟨htN, ht | ht⟩ := tail_mem.mp ht
      · obtain ⟨i, _, hiN, hi, hi'⟩ :=
          walk_down_cross hstep (a := 0) (b := t) (k := w t)
            (by omega) (by omega) (by omega) (by omega)
        have h : w i ≤ (r : ℤ) + 1 := by omega
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
          by simp only [downLevel, if_pos h]; omega⟩
      · obtain ⟨i, _, hiN, hi, hi'⟩ :=
          walk_down_cross hstep (a := t) (b := N) (k := w t - 1)
            (by omega) (by omega) (by omega) (by omega)
        have h : ¬ w i ≤ (r : ℤ) + 1 := by omega
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, by omega⟩,
          by simp only [downLevel, if_neg h]; omega⟩
    have hDcard : (D.card : ℤ) = w 0 := by
      change D.card = (w 0).toNat at hdown
      rw [hdown, Int.toNat_of_nonneg h0]
    omega
  · let L := (Finset.Ico 1 N).filter fun i => w i ≤ (r : ℤ)
    let H := (Finset.Ico 1 N).filter fun i => (N : ℤ) - r ≤ w i
    have low_mem {i : ℕ} : i ∈ L ↔ (1 ≤ i ∧ i < N) ∧ w i ≤ (r : ℤ) := by
      simp [L]
    have high_mem {i : ℕ} : i ∈ H ↔ (1 ≤ i ∧ i < N) ∧ (N : ℤ) - r ≤ w i := by
      simp [H]
    have hdisj : Disjoint L H := Finset.disjoint_left.mpr fun i hi hj => by
      have hl := (low_mem.mp hi).2
      have hh := (high_mem.mp hj).2
      omega
    have hsum : (L ∪ H).card = L.card + H.card := Finset.card_union_of_disjoint hdisj
    have hsubset : L ∪ H ⊆ T := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · obtain ⟨⟨_, hiN⟩, hw⟩ := low_mem.mp hi
        exact tail_mem.mpr ⟨hiN, Or.inl hw⟩
      · obtain ⟨⟨_, hiN⟩, hw⟩ := high_mem.mp hi
        exact tail_mem.mpr ⟨hiN, Or.inr hw⟩
    have hT : T.card ≤ L.card + H.card + 1 := by
      have hsub : T ⊆ insert 0 (L ∪ H) := by
        intro i hi
        by_cases hz : i = 0
        · exact Finset.mem_insert.mpr (Or.inl hz)
        · obtain ⟨hiN, hw⟩ := tail_mem.mp hi
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
            (hw.imp (fun h => low_mem.mpr ⟨⟨by omega, hiN⟩, h⟩)
              (fun h => high_mem.mpr ⟨⟨by omega, hiN⟩, h⟩))))
      have hinsert := (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 (L ∪ H))
      simpa only [hsum] using hinsert
    -- A crossing between the two tails visits every integer height in the middle interval.
    have hsmall : L.card ≤ r ∨ H.card ≤ r := by
      by_contra! hlarge
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
      obtain ⟨⟨_, hiN⟩, hiw⟩ := low_mem.mp hi
      obtain ⟨⟨_, hjN⟩, hjw⟩ := high_mem.mp hj
      let M := (Finset.range N).filter fun t => ¬ (w t ≤ (r : ℤ) ∨ (N : ℤ) - r ≤ w t)
      let K := Finset.Icc ((r : ℤ) + 1) ((N : ℤ) - r - 1)
      have hlevels : K.card ≤ M.card := by
        apply Finset.card_le_card_of_surjOn w
        intro k hk
        have ⟨hkl, hkh⟩ := Finset.mem_Icc.mp hk
        have hex : ∃ t, t < N ∧ w t = k := by
          by_cases hij : i ≤ j
          · obtain ⟨t, _, htN, htw⟩ :=
              walk_strict_cross hstep (k := k) hij (by omega) (Or.inl ⟨by omega, by omega⟩)
            exact ⟨t, by omega, htw⟩
          · obtain ⟨t, _, htN, htw⟩ :=
              walk_strict_cross hstep (k := k) (show j ≤ i by omega) (by omega)
                (Or.inr ⟨by omega, by omega⟩)
            exact ⟨t, by omega, htw⟩
        obtain ⟨t, htN, htw⟩ := hex
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htN, by omega⟩, htw⟩
      have hK : (K.card : ℤ) = (N : ℤ) - 2 * r - 1 := by
        dsimp [K]
        rw [Int.card_Icc]
        omega
      have hM : T.card + M.card = N := by
        simpa only [T, M, Finset.card_range] using
          (Finset.card_filter_add_card_filter_not (s := Finset.range N)
            fun t => w t ≤ (r : ℤ) ∨ (N : ℤ) - r ≤ w t)
      have hBoth := Finset.card_le_card hsubset
      omega
    have hlarge : L.card ≤ P.card ∧ H.card ≤ P.card := by
      rcases lt_or_gt_of_ne hd with hn | hp
      · constructor
        · apply Finset.card_le_card_of_surjOn Prod.snd
          intro t ht
          obtain ⟨⟨ht0, htN⟩, htw⟩ := low_mem.mp ht
          obtain ⟨s, hs0, hst, hsw⟩ :=
            walk_strict_cross hstep (a := 0) (b := t) (k := w t - d)
              (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
          exact ⟨(s, t), pair_mem (by omega) htN hst (by omega), rfl⟩
        · apply Finset.card_le_card_of_surjOn Prod.fst
          intro t ht
          obtain ⟨⟨ht0, htN⟩, htw⟩ := high_mem.mp ht
          obtain ⟨s, hts, hsN, hsw⟩ :=
            walk_strict_cross hstep (a := t) (b := N) (k := w t + d)
              (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
          exact ⟨(t, s), pair_mem ht0 hsN hts (by omega), rfl⟩
      · constructor
        · apply Finset.card_le_card_of_surjOn Prod.fst
          intro t ht
          obtain ⟨⟨ht0, htN⟩, htw⟩ := low_mem.mp ht
          obtain ⟨s, hts, hsN, hsw⟩ :=
            walk_strict_cross hstep (a := t) (b := N) (k := w t + d)
              (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
          exact ⟨(t, s), pair_mem ht0 hsN hts (by omega), rfl⟩
        · apply Finset.card_le_card_of_surjOn Prod.snd
          intro t ht
          obtain ⟨⟨ht0, htN⟩, htw⟩ := high_mem.mp ht
          obtain ⟨s, hs0, hst, hsw⟩ :=
            walk_strict_cross hstep (a := 0) (b := t) (k := w t - d)
              (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
          exact ⟨(s, t), pair_mem (by omega) htN hst (by omega), rfl⟩
    omega

open Finset

private def cutWord {N : ℕ} (t : ℕ) (i : Fin N) : Fin 2 :=
  if i.val < t then 0 else 1

private def reverseCutWord {N : ℕ} (t : ℕ) (i : Fin N) : Fin 2 :=
  if i.val < t then 1 else 0

private def gapWord {N : ℕ} (a b : ℕ) (i : Fin N) : Fin 2 :=
  if a ≤ i.val ∧ i.val < b then 0 else 1

private def prefixWalk {N : ℕ} (z : Fin N → Fin 2) (t : ℕ) : ℤ :=
  hammingDist (cutWord t) z

private def mismatch (x z : Fin 2) : ℤ := if x ≠ z then 1 else 0

private theorem hammingDist_int_sum {N : ℕ} (x z : Fin N → Fin 2) :
    (hammingDist x z : ℤ) = ∑ i : Fin N, mismatch (x i) (z i) := by
  simp only [hammingDist, mismatch, Finset.sum_boole]

private theorem bit_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private theorem reverseCut_dist {N : ℕ} (z : Fin N → Fin 2) (t : ℕ) :
    (hammingDist (reverseCutWord t) z : ℤ) = (N : ℤ) - prefixWalk z t := by
  have heq : (hammingDist (reverseCutWord t) z : ℤ) + prefixWalk z t = N := by
    rw [prefixWalk, hammingDist_int_sum, hammingDist_int_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin N, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases bit_eq_zero_or_one (z i) with hi | hi <;>
          by_cases ht : i.val < t <;> simp [cutWord, reverseCutWord, mismatch, hi, ht]
      _ = _ := by simp
  omega

private theorem prefixWalk_end {N : ℕ} (z : Fin N → Fin 2) :
    prefixWalk z N = (N : ℤ) - prefixWalk z 0 := by
  have hword : cutWord N = (reverseCutWord 0 : Fin N → Fin 2) := by
    funext i
    simp [cutWord, reverseCutWord, i.isLt]
  calc
    prefixWalk z N = (hammingDist (reverseCutWord 0) z : ℤ) := by rw [prefixWalk, hword]
    _ = _ := reverseCut_dist z 0

private theorem prefixWalk_zero_nonneg {N : ℕ} (z : Fin N → Fin 2) : 0 ≤ prefixWalk z 0 := by
  exact Int.natCast_nonneg _

private theorem prefixWalk_step_at {N : ℕ} (z : Fin N → Fin 2) {t : ℕ} (ht : t < N) :
    prefixWalk z (t + 1) - prefixWalk z t = if z ⟨t, ht⟩ = 0 then -1 else 1 := by
  let j : Fin N := ⟨t, ht⟩
  rw [prefixWalk, prefixWalk, hammingDist_int_sum, hammingDist_int_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · rcases bit_eq_zero_or_one (z j) with hj | hj
    · simp [j] at hj
      simp [j, cutWord, mismatch, hj, show t < t + 1 by omega]
    · simp [j] at hj
      simp [j, cutWord, mismatch, hj, show t < t + 1 by omega]
  · intro i _ hij
    have hval : i.val ≠ t := fun he => hij (Fin.ext he)
    by_cases hi : i.val < t
    · have hi' : i.val < t + 1 := by omega
      simp [cutWord, hi, hi']
    · have hi' : ¬ i.val < t + 1 := by omega
      simp [cutWord, hi, hi']
  · simp

private theorem prefixWalk_step {N : ℕ} (z : Fin N → Fin 2) {t : ℕ} (ht : t < N) :
    prefixWalk z (t + 1) - prefixWalk z t = -1 ∨
      prefixWalk z (t + 1) - prefixWalk z t = 1 := by
  rw [prefixWalk_step_at z ht]
  split <;> simp

private theorem prefixWalk_down_card {N : ℕ} (z : Fin N → Fin 2) :
    ((range N).filter fun i => prefixWalk z (i + 1) - prefixWalk z i = -1).card =
      (prefixWalk z 0).toNat := by
  have hzero : (prefixWalk z 0).toNat = (univ.filter fun i : Fin N => z i = 0).card := by
    simp only [prefixWalk, Int.toNat_natCast, hammingDist, cutWord, Nat.not_lt_zero, if_false]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rcases bit_eq_zero_or_one (z i) with hi | hi <;> simp [hi]
  rw [hzero]
  refine Finset.card_bij (fun i hi => ⟨i, mem_range.mp (mem_filter.mp hi).1⟩) ?_ ?_ ?_
  · intro i hi
    have ht := mem_range.mp (mem_filter.mp hi).1
    have hd := (mem_filter.mp hi).2
    rw [prefixWalk_step_at z ht] at hd
    simpa using hd
  · intro i _ j _ hij
    exact congrArg Fin.val hij
  · intro i hi
    have hz := (mem_filter.mp hi).2
    refine ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt, ?_⟩, rfl⟩
    simp [prefixWalk_step_at z i.isLt, hz]

private def jumpPositions {N : ℕ} (x : Fin N → Fin 2) : Finset (Fin N) :=
  univ.filter (fun i : Fin N => ∃ j : Fin N, j.val = i.val + 1 ∧ x i ≠ x j)

private theorem mem_jumpPositions {N : ℕ} {x : Fin N → Fin 2} {i : Fin N} :
    i ∈ jumpPositions x ↔ ∃ j : Fin N, j.val = i.val + 1 ∧ x i ≠ x j := by
  simp [jumpPositions]

private theorem eq_of_no_jump_between {N : ℕ} {x : Fin N → Fin 2} {a b : Fin N}
    (hab : a.val ≤ b.val)
    (h : ∀ i : Fin N, a.val ≤ i.val → i.val < b.val → i ∉ jumpPositions x) :
    x b = x a := by
  have haux : ∀ n, a.val ≤ n → n ≤ b.val → ∀ hn : n < N, x ⟨n, hn⟩ = x a := by
    intro n han
    induction n, han using Nat.le_induction with
    | base => intros; rfl
    | succ n han ih =>
        intro hnb hn
        let i : Fin N := ⟨n, by omega⟩
        have he : x i = x ⟨n + 1, hn⟩ := by
          by_contra hne
          exact h i han (by show n < b.val; omega) (mem_jumpPositions.mpr ⟨_, rfl, hne⟩)
        exact he.symm.trans (ih (by omega) i.isLt)
  exact haux b.val hab le_rfl b.isLt

private theorem exists_cut_of_jumps_lt_two {N : ℕ} (hN : 0 < N) (x : Fin N → Fin 2)
    (hx : OMA.S_mo_491521.jumps x < 2) :
    ∃ t < N, x = cutWord t ∨ x = reverseCutWord t := by
  let first : Fin N := ⟨0, hN⟩
  change (jumpPositions x).card < 2 at hx
  by_cases hempty : (jumpPositions x).card = 0
  · have he := Finset.card_eq_zero.mp hempty
    have hall (i : Fin N) : x i = x first :=
      eq_of_no_jump_between (Nat.zero_le _) (fun j _ _ => by simp [he])
    refine ⟨0, hN, ?_⟩
    rcases bit_eq_zero_or_one (x first) with h | h
    · right
      funext i
      simp [reverseCutWord, hall i, h]
    · left
      funext i
      simp [cutWord, hall i, h]
  · have hcard : (jumpPositions x).card = 1 := by omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    have hjmem : j ∈ jumpPositions x := by simp [hj]
    obtain ⟨k, hk, hne⟩ := mem_jumpPositions.mp hjmem
    have hleft (i : Fin N) (hi : i.val < k.val) : x i = x first := by
      apply eq_of_no_jump_between (Nat.zero_le _)
      intro p _ hp
      rw [hj, Finset.mem_singleton]
      intro h
      have hv := congrArg Fin.val h
      omega
    have hjfirst : x j = x first := hleft j (by omega)
    have hright (i : Fin N) (hi : k.val ≤ i.val) : x i = x k := by
      apply eq_of_no_jump_between hi
      intro p hp _
      rw [hj, Finset.mem_singleton]
      intro h
      have hv := congrArg Fin.val h
      omega
    refine ⟨k.val, k.isLt, ?_⟩
    rcases bit_eq_zero_or_one (x first) with hfirst | hfirst
    · have hk' : x k = 1 := by
        rcases bit_eq_zero_or_one (x k) with h | h
        · exact False.elim (hne (by rw [hjfirst, hfirst, h]))
        · exact h
      left
      funext i
      by_cases hi : i.val < k.val
      · simp [cutWord, hi, hleft i hi, hfirst]
      · simp [cutWord, hi, hright i (Nat.le_of_not_gt hi), hk']
    · have hk' : x k = 0 := by
        rcases bit_eq_zero_or_one (x k) with h | h
        · exact h
        · exact False.elim (hne (by rw [hjfirst, hfirst, h]))
      right
      funext i
      by_cases hi : i.val < k.val
      · simp [reverseCutWord, hi, hleft i hi, hfirst]
      · simp [reverseCutWord, hi, hright i (Nat.le_of_not_gt hi), hk']

private theorem prefixWalk_low_jump_bound {N r : ℕ} (z : Fin N → Fin 2) (hNr : 2 * r + 4 ≤ N) :
    (univ.filter (fun x : Fin N → Fin 2 =>
      OMA.S_mo_491521.jumps x < 2 ∧ hammingDist x z ≤ r)).card ≤
    ((range N).filter fun i => prefixWalk z i ≤ (r : ℤ) ∨
      (N : ℤ) - r ≤ prefixWalk z i).card := by
  classical
  let s := univ.filter (fun x : Fin N → Fin 2 =>
    OMA.S_mo_491521.jumps x < 2 ∧ hammingDist x z ≤ r)
  have hrep (x : Fin N → Fin 2) (hx : x ∈ s) :
      ∃ t < N, x = cutWord t ∨ x = reverseCutWord t :=
    exists_cut_of_jumps_lt_two (by omega) x (mem_filter.mp hx).2.1
  let encode (x : Fin N → Fin 2) := if hx : x ∈ s then (hrep x hx).choose else 0
  have hencode (x : Fin N → Fin 2) (hx : x ∈ s) :
      encode x < N ∧ (x = cutWord (encode x) ∨ x = reverseCutWord (encode x)) := by
    simpa [encode, hx] using (hrep x hx).choose_spec
  have horient (x : Fin N → Fin 2) (hx : x ∈ s) :
      (x = cutWord (encode x) ∧ prefixWalk z (encode x) ≤ (r : ℤ)) ∨
      (x = reverseCutWord (encode x) ∧ (N : ℤ) - r ≤ prefixWalk z (encode x)) := by
    have hd : (hammingDist x z : ℤ) ≤ (r : ℤ) := by exact_mod_cast (mem_filter.mp hx).2.2
    rcases (hencode x hx).2 with h | h
    · rw [h] at hd
      exact Or.inl ⟨h, hd⟩
    · rw [h, reverseCut_dist] at hd
      exact Or.inr ⟨h, by omega⟩
  change s.card ≤ _
  apply Finset.card_le_card_of_injOn encode
  · intro x hx
    change x ∈ s at hx
    exact mem_filter.mpr ⟨mem_range.mpr (hencode x hx).1,
      (horient x hx).elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)⟩
  · intro x hx y hy hxy
    change x ∈ s at hx
    change y ∈ s at hy
    rcases horient x hx with ⟨hxc, hxd⟩ | ⟨hxc, hxd⟩ <;>
      rcases horient y hy with ⟨hyc, hyd⟩ | ⟨hyc, hyd⟩
    · rw [hxc, hyc, hxy]
    · rw [hxy] at hxd
      omega
    · rw [hxy] at hxd
      omega
    · rw [hxc, hyc, hxy]

private theorem gapWord_dist {N a b : ℕ} (z : Fin N → Fin 2) (hab : a ≤ b) :
    (hammingDist (gapWord a b) z : ℤ) =
      prefixWalk z 0 + prefixWalk z b - prefixWalk z a := by
  simp only [prefixWalk, hammingDist_int_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [gapWord, cutWord, Nat.not_lt_zero, if_false]
  by_cases hia : i.val < a
  · have hib : i.val < b := by omega
    have hia' : ¬ a ≤ i.val := by omega
    simp [hia, hib, hia']
  · have hia' : a ≤ i.val := by omega
    by_cases hib : i.val < b <;> simp [hia, hib, hia']

private theorem mem_jumpPositions_gapWord {N a b : ℕ} (hab : a < b) (hb : b < N)
    (i : Fin N) :
    i ∈ jumpPositions (gapWord a b) ↔ i.val + 1 = a ∨ i.val + 1 = b := by
  rw [mem_jumpPositions]
  constructor
  · rintro ⟨j, hj, hne⟩
    by_cases hi : a ≤ i.val ∧ i.val < b <;> by_cases hj' : a ≤ j.val ∧ j.val < b
    · exact False.elim (hne (by simp [gapWord, hi, hj']))
    · right
      omega
    · left
      omega
    · exact False.elim (hne (by simp [gapWord, hi, hj']))
  · intro h
    have hnext : i.val + 1 < N := by omega
    refine ⟨⟨i.val + 1, hnext⟩, rfl, ?_⟩
    rcases h with ha | hb'
    · have hi : ¬ (a ≤ i.val ∧ i.val < b) := by omega
      have hj : a ≤ i.val + 1 ∧ i.val + 1 < b := by omega
      simpa only [gapWord, if_neg hi, if_pos hj] using (show (1 : Fin 2) ≠ 0 by decide)
    · have hi : a ≤ i.val ∧ i.val < b := by omega
      have hj : ¬ (a ≤ i.val + 1 ∧ i.val + 1 < b) := by omega
      simpa only [gapWord, if_pos hi, if_neg hj] using (show (0 : Fin 2) ≠ 1 by decide)

private theorem jumps_gapWord {N a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b < N) :
    OMA.S_mo_491521.jumps (gapWord a b : Fin N → Fin 2) = 2 := by
  let p : Fin N := ⟨a - 1, by omega⟩
  let q : Fin N := ⟨b - 1, by omega⟩
  have hset : jumpPositions (gapWord a b) = {p, q} := by
    ext i
    rw [mem_jumpPositions_gapWord hab hb, Finset.mem_insert, Finset.mem_singleton]
    simp only [Fin.ext_iff, p, q]
    omega
  have hne : p ≠ q := by
    intro hpq
    have h := congrArg Fin.val hpq
    change a - 1 = b - 1 at h
    omega
  change (jumpPositions (gapWord a b : Fin N → Fin 2)).card = 2
  rw [hset, Finset.card_pair_eq_two_iff]
  exact hne

private theorem gapWord_zero_iff {N a b : ℕ} (i : Fin N) :
    gapWord a b i = 0 ↔ a ≤ i.val ∧ i.val < b := by
  by_cases hi : a ≤ i.val ∧ i.val < b <;> simp [gapWord, hi]

private theorem gapWord_bounds_of_eq {N a b c d : ℕ} (hab : a < b) (hb : b < N)
    (he : (gapWord a b : Fin N → Fin 2) = gapWord c d) : c ≤ a ∧ b ≤ d := by
  let l : Fin N := ⟨a, by omega⟩
  let u : Fin N := ⟨b - 1, by omega⟩
  have hl : gapWord a b l = 0 := (gapWord_zero_iff l).mpr ⟨le_rfl, hab⟩
  have hu : gapWord a b u = 0 := (gapWord_zero_iff u).mpr (by
    change a ≤ b - 1 ∧ b - 1 < b
    omega)
  rw [he] at hl hu
  refine ⟨((gapWord_zero_iff l).mp hl).1, ?_⟩
  have h := ((gapWord_zero_iff u).mp hu).2
  change b - 1 < d at h
  omega

private theorem prefixWalk_shell_bound {N r : ℕ} (z : Fin N → Fin 2) (hN : 0 < N) :
    (((Ico 1 N) ×ˢ (Ico 1 N)).filter fun ab =>
      ab.1 < ab.2 ∧ prefixWalk z ab.2 - prefixWalk z ab.1 = (r : ℤ) + 1 - prefixWalk z 0).card ≤
    (univ.filter (fun x : Fin N → Fin 2 =>
      (OMA.S_mo_491521.jumps x = 2 ∧ hammingDist x z = r + 1) ∧ x ⟨0, hN⟩ = 1)).card := by
  apply Finset.card_le_card_of_injOn (fun ab : ℕ × ℕ => (gapWord ab.1 ab.2 : Fin N → Fin 2))
  · rintro ⟨a, b⟩ hp
    obtain ⟨⟨ha, _⟩, ⟨_, hb⟩⟩ := (mem_product.mp (mem_filter.mp hp).1).imp mem_Ico.mp mem_Ico.mp
    obtain ⟨hab, hd⟩ := (mem_filter.mp hp).2
    change prefixWalk z b - prefixWalk z a = (r : ℤ) + 1 - prefixWalk z 0 at hd
    have hd' := gapWord_dist (a := a) (b := b) z (Nat.le_of_lt hab)
    have hr : hammingDist (gapWord a b) z = r + 1 := by omega
    apply mem_filter.mpr
    exact ⟨mem_univ _, ⟨⟨jumps_gapWord ha hab hb, hr⟩, by simp [gapWord, show ¬ a ≤ 0 by omega]⟩⟩
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
    have hb := (mem_Ico.mp (mem_product.mp (mem_filter.mp hp).1).2).2
    have hd := (mem_Ico.mp (mem_product.mp (mem_filter.mp hq).1).2).2
    have hab := (mem_filter.mp hp).2.1
    have hcd := (mem_filter.mp hq).2.1
    have h₁ := gapWord_bounds_of_eq hab hb he
    have h₂ := gapWord_bounds_of_eq hcd hd he.symm
    exact Prod.ext (by omega) (by omega)

open OMA.S_mo_491521 in
private theorem hammingTwo_goal
    (h : ∀ (m r : ℕ) (z : Fin (m + 3) → Fin 2), 2*r+4 ≤ m+3 →
      (univ.filter fun x => jumps x < 2 ∧ hammingDist x z ≤ r).card ≤
        r+1+(univ.filter fun x => (jumps x = 2 ∧ hammingDist x z = r+1) ∧ x 0 = 1).card) :
    OMA.R_mo_491521_R3_H2_R1.H1 := by
  intro m k r s hk _ hn _ _ _ _ z _
  subst k
  dsimp only
  intro _ _
  simp only [Nat.reduceDiv, range_one, sum_singleton, Nat.choose_zero_right, zero_add, Nat.sub_self,
    range_zero, sum_empty, mul_zero, add_zero, one_mul, Nat.choose_one_right]
  rw [hammingBall_split z r jumps]
  have hle := h m r z hn
  omega

theorem OMA.solution : OMA.R_mo_491521_R3_H2_R1.H1 := by
  apply hammingTwo_goal
  intro m r z hn
  have hstep : ∀ i < m+3, prefixWalk z (i+1) = prefixWalk z i + 1 ∨
      prefixWalk z (i+1) = prefixWalk z i - 1 := by
    intro i hi
    rcases prefixWalk_step z hi with h | h
    · right; omega
    · left; omega
  have hdown : ((range (m+3)).filter fun i => prefixWalk z (i+1) = prefixWalk z i - 1).card =
      (prefixWalk z 0).toNat := by
    have hfilter : (range (m+3)).filter (fun i => prefixWalk z (i+1) = prefixWalk z i - 1) =
        (range (m+3)).filter (fun i => prefixWalk z (i+1) - prefixWalk z i = -1) := by
      ext i
      simp only [mem_filter]
      constructor <;> rintro ⟨hi, h⟩ <;> exact ⟨hi, by omega⟩
    rw [hfilter, prefixWalk_down_card]
  have hw := walkTail_le_shell hn (prefixWalk z) (prefixWalk_end z) hstep hdown
    (prefixWalk_zero_nonneg z)
  have hlow := prefixWalk_low_jump_bound z hn
  have hshell := prefixWalk_shell_bound (r := r) z (by omega)
  exact hlow.trans (hw.trans (Nat.add_le_add_left hshell _))

