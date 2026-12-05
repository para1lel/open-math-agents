import OMAReductions.R_oeis_a381003_R1_H2_R1

-- Credit: @para1lel
namespace OMA.R_oeis_a381003_R1_H2_R1

private def BoundedSolution (a : ℕ → ℕ) : Prop :=
  (∀ i, a i ≤ i ^ 2) ∧ ∀ i, 0 < i → 0 < a i ∧ a i + a (i - a i) = a (i + a i)

private def Feasible (w : List ℕ) : Prop := ∀ i < w.length,
  w.getD i 0 ≤ i ^ 2 ∧ (0 < i → 0 < w.getD i 0 ∧
    (i + w.getD i 0 < w.length →
      w.getD i 0 + w.getD (i - w.getD i 0) 0 = w.getD (i + w.getD i 0) 0))

private def wordPrefix (a : ℕ → ℕ) (m : ℕ) : List ℕ := List.ofFn fun j : Fin m => a j

@[simp] private theorem prefix_length (a : ℕ → ℕ) (m : ℕ) : (wordPrefix a m).length = m :=
  List.length_ofFn

private theorem prefix_entry (a : ℕ → ℕ) {m i : ℕ} (hi : i < m) :
    (wordPrefix a m).getD i 0 = a i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [wordPrefix]

private theorem feasible_prefix {a : ℕ → ℕ} (ha : BoundedSolution a) (m : ℕ) :
    Feasible (wordPrefix a m) := by
  intro i hi
  rw [prefix_length] at hi
  rw [prefix_entry _ hi]
  refine ⟨ha.1 i, fun hp => ⟨(ha.2 i hp).1, fun hend => ?_⟩⟩
  rw [prefix_length] at hend
  rw [prefix_entry _ ((Nat.sub_le ..).trans_lt hi), prefix_entry _ hend]
  exact (ha.2 i hp).2

private theorem half_bounded : BoundedSolution (fun i => (i + 1) / 2) := by
  constructor
  · intro i
    have h : i ≤ i * i := by
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · simp
      · simpa using Nat.mul_le_mul_right i (show 1 ≤ i from hip)
    rw [pow_two]
    dsimp
    omega
  · intro i hi
    dsimp
    constructor <;> omega

private theorem take_entry {w : List ℕ} {m i : ℕ} (hm : m ≤ w.length) (hi : i < m) :
    (w.take m).getD i 0 = w.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_take_of_le hm]),
    List.getD_eq_getElem _ _ (hi.trans_le hm), List.getElem_take]

private theorem feasible_take {w : List ℕ} (hw : Feasible w) {m : ℕ} (hm : m ≤ w.length) :
    Feasible (w.take m) := by
  intro i hi
  have hl := List.length_take_of_le hm
  rw [hl] at hi
  rw [take_entry hm hi]
  have h := hw i (hi.trans_le hm)
  refine ⟨h.1, fun hp => ⟨(h.2 hp).1, fun hend => ?_⟩⟩
  rw [hl] at hend
  rw [take_entry hm ((Nat.sub_le ..).trans_lt hi), take_entry hm hend]
  exact (h.2 hp).2 (hend.trans_le hm)

private def CompareThrough (d : ℕ) (w v : List ℕ) : Prop :=
  ∀ i < d, (∀ j < i, w.getD j 0 = v.getD j 0) → w.getD i 0 ≤ v.getD i 0

private def LeastAt (m : ℕ) (w : List ℕ) : Prop :=
  w.length = m ∧ Feasible w ∧ ∀ v, v.length = m → Feasible v → CompareThrough m w v

/-- Minimize one entry at a time among the words that agree with the previous choices. -/
private theorem exists_minimizer {P : List ℕ → Prop} (hP : ∃ w, P w) (d : ℕ) :
    ∃ w, P w ∧ ∀ v, P v → CompareThrough d w v := by
  classical
  induction d with
  | zero =>
    obtain ⟨w, hw⟩ := hP
    exact ⟨w, hw, fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ d ih =>
    obtain ⟨u, hu, hmin⟩ := ih
    let Q (x : ℕ) := ∃ w, P w ∧ (∀ j < d, w.getD j 0 = u.getD j 0) ∧ w.getD d 0 = x
    have hQ : ∃ x, Q x := ⟨u.getD d 0, u, hu, fun _ _ => rfl, rfl⟩
    obtain ⟨w, hw, hwu, hwd⟩ := Nat.find_spec hQ
    refine ⟨w, hw, fun v hv i hi hprev => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hid | rfl
    · rw [hwu i hid]
      exact hmin v hv i hid fun j hj => (hwu j (hj.trans hid)).symm.trans (hprev j hj)
    · rw [hwd]
      exact Nat.find_min' hQ ⟨v, hv, fun j hj => (hprev j hj).symm.trans (hwu j hj), rfl⟩

private theorem exists_least (m : ℕ) : ∃ w, LeastAt m w := by
  have h : ∃ w, w.length = m ∧ Feasible w :=
    ⟨_, prefix_length _ _, feasible_prefix half_bounded m⟩
  obtain ⟨w, ⟨hlen, hw⟩, hmin⟩ := exists_minimizer h m
  exact ⟨w, hlen, hw, fun v hv hf => hmin v ⟨hv, hf⟩⟩

private theorem least_mono_at {w : ℕ → List ℕ} (hw : ∀ m, LeastAt m (w m))
    {m k i : ℕ} (hmk : m ≤ k) (him : i < m)
    (hprev : ∀ j < i, (w m).getD j 0 = (w k).getD j 0) :
    (w m).getD i 0 ≤ (w k).getD i 0 := by
  have hk : m ≤ (w k).length := by rwa [(hw k).1]
  rw [← take_entry hk him]
  apply (hw m).2.2 _ (List.length_take_of_le hk) (feasible_take (hw k).2.1 hk) i him
  intro j hj
  rw [take_entry hk (hj.trans him)]
  exact hprev j hj

/-- After the earlier entries stabilize, the next entry is nondecreasing and bounded. -/
private theorem least_stabilizes {w : ℕ → List ℕ} (hw : ∀ m, LeastAt m (w m)) (d : ℕ) :
    ∃ N ≥ d, ∀ m ≥ N, ∀ i < d, (w m).getD i 0 = (w N).getD i 0 := by
  classical
  induction d with
  | zero => exact ⟨0, le_rfl, fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ d ih =>
    obtain ⟨K, hdK, hK⟩ := ih
    let B := K + 1
    have hKB : K ≤ B := Nat.le_succ K
    have hdB : d + 1 ≤ B := Nat.succ_le_succ hdK
    let P (x : ℕ) := ∃ k ≥ B, (w k).getD d 0 = x
    have hb : ∀ k ≥ B, (w k).getD d 0 ≤ d ^ 2 := by
      intro k hk
      exact ((hw k).2.1 d (by rw [(hw k).1]; exact hdB.trans hk)).1
    obtain ⟨N, hNB, hN⟩ := Nat.findGreatest_spec (P := P) (hb B le_rfl) ⟨B, le_rfl, rfl⟩
    refine ⟨N, hdB.trans hNB, fun m hm i hi => ?_⟩
    have hNK := hKB.trans hNB
    have hmK := hNK.trans hm
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hid | rfl
    · exact (hK m hmK i hid).trans (hK N hNK i hid).symm
    · apply le_antisymm
      · rw [hN]
        exact Nat.le_findGreatest (hb m (hNB.trans hm)) ⟨m, hNB.trans hm, rfl⟩
      · exact least_mono_at hw hm (hdB.trans hNB) fun j hj =>
          (hK N hNK j hj).trans (hK m hmK j hj).symm

private theorem exists_limit {w : ℕ → List ℕ} (hw : ∀ m, LeastAt m (w m)) :
    ∃ a : ℕ → ℕ, ∀ d, ∃ N ≥ d, ∀ m ≥ N, ∀ i < d, (w m).getD i 0 = a i := by
  choose N hN hstable using least_stabilizes hw
  refine ⟨fun i => (w (N (i + 1))).getD i 0, fun d => ⟨N d, hN d, ?_⟩⟩
  intro m hm i hi
  let k := max (N d) (N (i + 1))
  exact (hstable d m hm i hi).trans <| (hstable d k (le_max_left ..) i hi).symm.trans <|
    hstable (i + 1) k (le_max_right ..) i (Nat.lt_succ_self i)

private theorem bounded_limit {w : ℕ → List ℕ} (hw : ∀ m, LeastAt m (w m))
    {a : ℕ → ℕ} (ha : ∀ d, ∃ N ≥ d, ∀ m ≥ N, ∀ i < d, (w m).getD i 0 = a i) :
    BoundedSolution a := by
  constructor
  · intro i
    obtain ⟨N, hN, he⟩ := ha (i + 1)
    have h := ((hw N).2.1 i (by rwa [(hw N).1])).1
    rw [he N le_rfl i (Nat.lt_succ_self i)] at h
    exact h
  · intro i hp
    obtain ⟨N, hN, he⟩ := ha (i + a i + 1)
    have hi : i < i + a i + 1 := by omega
    have h := ((hw N).2.1 i (by rw [(hw N).1]; omega)).2 hp
    rw [he N le_rfl i hi] at h
    refine ⟨h.1, ?_⟩
    have hleft := he N le_rfl (i - a i) ((Nat.sub_le ..).trans_lt hi)
    have hright := he N le_rfl (i + a i) (Nat.lt_succ_self _)
    simpa only [hleft, hright] using h.2 (by rwa [(hw N).1])

end OMA.R_oeis_a381003_R1_H2_R1

open OMA.R_oeis_a381003_R1_H2_R1 in
theorem OMA.solution : OMA.R_oeis_a381003_R1_H2_R1.H1 := by
  choose w hw using exists_least
  obtain ⟨a, ha⟩ := exists_limit hw
  refine ⟨a, bounded_limit hw ha, ?_, ?_⟩
  · intro b hb i hprev
    obtain ⟨N, hN, he⟩ := ha (i + 1)
    have h := (hw N).2.2 (wordPrefix b N) (prefix_length _ _) (feasible_prefix hb N) i hN
    rw [he N le_rfl i (Nat.lt_succ_self i), prefix_entry _ hN] at h
    apply h
    intro j hj
    rw [he N le_rfl j (hj.trans (Nat.lt_succ_self i)), prefix_entry _ (hj.trans hN), hprev j hj]
  · intro n L
    obtain ⟨N, _, he⟩ := ha (n + 1)
    let m := max N (max L n + 1)
    have hm : max L n < m := (Nat.lt_succ_self _).trans_le (le_max_right ..)
    refine ⟨w m, by rwa [(hw m).1], (hw m).2.1, ?_, ?_⟩
    · intro i hi
      exact he m (le_max_left ..) i (Nat.lt_succ_of_le hi)
    · intro v hv hf i hi hprev
      have him : i < m := hi.trans_lt ((le_max_right L n).trans_lt hm)
      exact (hw m).2.2 v (hv.trans (hw m).1) hf i him hprev
