import OMAReductions.R_erdos_528_R1

/-!
# Proof of `erdos-528.R1.H3` (Kesten asymptotic for the connective constant)

We prove unconditionally that
`C k = 2 * k - 1 - 1 / (2 * k) + O(1 / k ^ 2)` as `k → ∞`:
1. Step-sequence representation of self-avoiding walks (`Fin n → Fin k × Bool`) and Fekete's
   submultiplicativity lemma establishing `Tendsto (fun n => (f n k : ℝ) ^ (1 / n)) atTop (𝓝 (C k))`.
2. Upper bound `C k ≤ 2 * k - 1 - 1 / (2 * k) + 2 / k ^ 2` for `k ≥ 2` via a 3-state weighted
   automaton forbidding reversals and 4-cycles.
3. Lower bound `C k ≥ 2 * k - 1 - 1 / (2 * k) - O(1 / k ^ 2)` for `k ≥ 10`:
   - Last-visit chronological loop erasure decomposing non-reversing walks injectively into a
     self-avoiding backbone and non-reversing closed loops:
     `∑_{n ≤ N} U_n z^n ≤ L_N(z) * ∑_{m ≤ N} f(m, k) * (z * L_N(z))^m`.
   - Free-group backtracking tree insertion (`A(x) * L(x * B(x)) ≤ G(x)`) evaluated at
     `x = 1 / (2 * k)`, where `B(x) = 2 * k / (2 * k - 1)` and `A(x) = (2 * k - 1) / (2 * k - 2)`.
   - Exact multinomial count + 1D Gamma/Bessel integral upper bound
     `G(1 / (2 * k)) ≤ 1 + 1 / (2 * k) + 3 / (4 * k ^ 2) + O(1 / k ^ 3)` using only
     `I0_trunc N s ≤ exp (s ^ 2 / 4)` and `I0_trunc N s ≤ exp s / sqrt s`.
-/

namespace OMA.P_erdos_528_R1_H3

open OMA.S_erdos_528 Filter Asymptotics MeasureTheory Set
open scoped Topology BigOperators

/-! ## Section 1: Step representation of walks and Fekete limit -/

private abbrev Step (k : ℕ) := Fin k × Bool

private def opp {k : ℕ} (s : Step k) : Step k := (s.1, !s.2)

private lemma opp_opp {k : ℕ} (s : Step k) : opp (opp s) = s := by
  rcases s with ⟨j, b⟩
  simp [opp]

private lemma opp_ne {k : ℕ} (s : Step k) : opp s ≠ s := by
  rcases s with ⟨j, b⟩
  cases b <;> simp [opp]

private lemma opp_injective {k : ℕ} : Function.Injective (@opp k) := by
  intro a b h
  have := congrArg opp h
  simpa [opp_opp] using this

private def stepVec {k : ℕ} (s : Step k) : Fin k → ℤ :=
  fun j => if j = s.1 then (if s.2 then 1 else -1) else 0

private lemma stepVec_opp {k : ℕ} (s : Step k) (j : Fin k) :
    stepVec (opp s) j = - stepVec s j := by
  rcases s with ⟨i, b⟩
  by_cases h : j = i
  · subst h
    cases b <;> simp [stepVec, opp]
  · simp [stepVec, opp, h]

private lemma stepVec_injective {k : ℕ} : Function.Injective (@stepVec k) := by
  intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have h1 := congrFun h i₁
  simp only [stepVec, ↓reduceIte] at h1
  by_cases hij : i₁ = i₂
  · subst hij
    simp only [↓reduceIte] at h1
    cases b₁ <;> cases b₂ <;> simp at h1 ⊢
  · simp only [hij, ↓reduceIte] at h1
    cases b₁ <;> simp at h1

private lemma stepVec_l1 {k : ℕ} (s : Step k) : ∑ j : Fin k, |stepVec s j| = 1 := by
  rw [Finset.sum_eq_single s.1]
  · rcases s with ⟨i, b⟩; cases b <;> simp [stepVec]
  · intro j _ hj
    simp [stepVec, hj]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma exists_stepVec_of_l1 {k : ℕ} {v : Fin k → ℤ} (hv : ∑ j : Fin k, |v j| = 1) :
    ∃ s : Step k, v = stepVec s := by
  have hne : ∃ j : Fin k, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ j : Fin k, |v j| = 0 := by simp [hall]
    omega
  obtain ⟨j₀, hj₀⟩ := hne
  have habs_ge : 1 ≤ |v j₀| := by
    have : 0 < |v j₀| := abs_pos.mpr hj₀
    omega
  have hrest : ∑ j ∈ Finset.univ.erase j₀, |v j| + |v j₀| = 1 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ j₀), hv]
  have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, |v j| :=
    Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have habs_eq : |v j₀| = 1 := by omega
  have hrest_zero : ∑ j ∈ Finset.univ.erase j₀, |v j| = 0 := by omega
  have hother : ∀ j : Fin k, j ≠ j₀ → v j = 0 := by
    intro j hj
    have hmem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
    have hle : |v j| ≤ ∑ i ∈ Finset.univ.erase j₀, |v i| :=
      Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _) hmem
    have hnn : 0 ≤ |v j| := abs_nonneg _
    have : |v j| = 0 := by omega
    exact abs_eq_zero.mp this
  rcases eq_or_eq_neg_of_abs_eq habs_eq with hpos | hneg
  · refine ⟨(j₀, true), funext fun j => ?_⟩
    by_cases hj : j = j₀
    · subst hj; simp [stepVec, hpos]
    · simp [stepVec, hj, hother j hj]
  · refine ⟨(j₀, false), funext fun j => ?_⟩
    by_cases hj : j = j₀
    · subst hj; simp [stepVec, hneg]
    · simp [stepVec, hj, hother j hj]

private def posList {k : ℕ} (u : List (Step k)) : Fin k → ℤ :=
  fun j => (u.map (fun s => stepVec s j)).sum

private lemma posList_nil {k : ℕ} : posList ([] : List (Step k)) = 0 := by
  funext j; simp [posList]

private lemma posList_cons {k : ℕ} (s : Step k) (u : List (Step k)) (j : Fin k) :
    posList (s :: u) j = stepVec s j + posList u j := by
  simp [posList]

private lemma posList_append {k : ℕ} (u v : List (Step k)) (j : Fin k) :
    posList (u ++ v) j = posList u j + posList v j := by
  simp [posList, List.map_append, List.sum_append]

private lemma posList_append_eq {k : ℕ} (u v : List (Step k)) :
    posList (u ++ v) = posList u + posList v := by
  funext j; exact posList_append u v j

private lemma posList_singleton {k : ℕ} (s : Step k) : posList [s] = stepVec s := by
  funext j; simp [posList]

private def walkOf {n k : ℕ} (u : Fin n → Step k) (i : Fin (n + 1)) : Fin k → ℤ :=
  posList ((List.ofFn u).take i.val)

private lemma walkOf_zero {n k : ℕ} (u : Fin n → Step k) : walkOf u 0 = 0 := by
  simp [walkOf, posList_nil]

private lemma take_succ_ofFn {n : ℕ} {α : Type*} (u : Fin n → α) (i : Fin n) :
    (List.ofFn u).take (i.val + 1) = (List.ofFn u).take i.val ++ [u i] := by
  have hi : i.val < (List.ofFn u).length := by simp
  rw [List.take_succ_eq_append_getElem hi]
  simp

private lemma walkOf_step {n k : ℕ} (u : Fin n → Step k) (i : Fin n) (j : Fin k) :
    walkOf u i.succ j - walkOf u i.castSucc j = stepVec (u i) j := by
  simp only [walkOf, Fin.val_succ, Fin.val_castSucc]
  rw [take_succ_ofFn, posList_append, posList_singleton]
  ring

private lemma walkOf_injective_fn {n k : ℕ} :
    Function.Injective (fun u : Fin n → Step k => walkOf u) := by
  intro u₁ u₂ h
  funext i
  apply stepVec_injective
  funext j
  have h1 := walkOf_step u₁ i j
  have h2 := walkOf_step u₂ i j
  have h' : walkOf u₁ = walkOf u₂ := h
  rw [h'] at h1
  linarith

private lemma walkOf_eq_of_steps {n k : ℕ} {w : Fin (n + 1) → Fin k → ℤ}
    (hw0 : w 0 = 0) (u : Fin n → Step k)
    (hstep : ∀ i : Fin n, ∀ j : Fin k, w i.succ j - w i.castSucc j = stepVec (u i) j) :
    w = walkOf u := by
  funext i
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    change w 0 = walkOf u 0
    rw [hw0, walkOf_zero]
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt_succ hm
    have hprev := ih (Nat.lt_succ_of_lt hm')
    funext j
    have h1 := hstep ⟨m, hm'⟩ j
    have h2 := walkOf_step u ⟨m, hm'⟩ j
    have hprevj := congrFun hprev j
    change w ⟨m + 1, hm⟩ j = walkOf u ⟨m + 1, hm⟩ j
    change w ⟨m + 1, hm⟩ j - w ⟨m, Nat.lt_succ_of_lt hm'⟩ j = stepVec (u ⟨m, hm'⟩) j at h1
    change walkOf u ⟨m + 1, hm⟩ j - walkOf u ⟨m, Nat.lt_succ_of_lt hm'⟩ j =
      stepVec (u ⟨m, hm'⟩) j at h2
    linarith

private lemma isSelfAvoidingWalk_walkOf_iff {n k : ℕ} (u : Fin n → Step k) :
    IsSelfAvoidingWalk n k (walkOf u) ↔ Function.Injective (walkOf u) := by
  constructor
  · exact fun h => h.2.2
  · intro hinj
    refine ⟨walkOf_zero u, ?_, hinj⟩
    intro i
    have h : ∀ j, |walkOf u i.succ j - walkOf u i.castSucc j| = |stepVec (u i) j| := by
      intro j; rw [walkOf_step]
    simp_rw [h]
    exact stepVec_l1 (u i)

private noncomputable def sawFinset (n k : ℕ) : Finset (Fin n → Step k) := by
  classical
  exact Finset.univ.filter (fun u => Function.Injective (walkOf u))

private lemma card_sawFinset_eq_f (n k : ℕ) : (sawFinset n k).card = f n k := by
  classical
  unfold f
  have himg : {w : Fin (n + 1) → Fin k → ℤ | IsSelfAvoidingWalk n k w} =
      ((sawFinset n k).image walkOf : Set (Fin (n + 1) → Fin k → ℤ)) := by
    ext w
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, sawFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · intro hw
      have hstep : ∀ i : Fin n, ∃ s : Step k,
          (fun j => w i.succ j - w i.castSucc j) = stepVec s :=
        fun i => exists_stepVec_of_l1 (hw.2.1 i)
      choose u hu using hstep
      have hw_eq : w = walkOf u := walkOf_eq_of_steps hw.1 u (fun i j => congrFun (hu i) j)
      refine ⟨u, ?_, hw_eq.symm⟩
      rw [← hw_eq]
      exact hw.2.2
    · rintro ⟨u, hinj, rfl⟩
      exact (isSelfAvoidingWalk_walkOf_iff u).mpr hinj
  rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ walkOf_injective_fn]

private lemma pow_le_f (n k : ℕ) : k ^ n ≤ f n k := by
  classical
  rw [← card_sawFinset_eq_f]
  let emb : (Fin n → Fin k) → (Fin n → Step k) := fun g i => (g i, true)
  have hemb_inj : Function.Injective emb := by
    intro g₁ g₂ h
    funext i
    have := congrFun h i
    exact congrArg Prod.fst this
  have hemb_mem : ∀ g : Fin n → Fin k, emb g ∈ sawFinset n k := by
    intro g
    simp only [sawFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum : ∀ i : Fin (n + 1), ∑ j : Fin k, walkOf (emb g) i j = (i.val : ℤ) := by
      intro ⟨m, hm⟩
      induction m with
      | zero =>
        change ∑ j : Fin k, walkOf (emb g) 0 j = 0
        simp [walkOf_zero]
      | succ m ih =>
        have hm' : m < n := Nat.lt_of_succ_lt_succ hm
        have hprev := ih (Nat.lt_succ_of_lt hm')
        have hstep : ∑ j : Fin k, (walkOf (emb g) ⟨m + 1, hm⟩ j -
            walkOf (emb g) ⟨m, Nat.lt_succ_of_lt hm'⟩ j) = 1 := by
          have h1 : ∀ j, walkOf (emb g) ⟨m + 1, hm⟩ j -
              walkOf (emb g) ⟨m, Nat.lt_succ_of_lt hm'⟩ j = stepVec (emb g ⟨m, hm'⟩) j :=
            fun j => walkOf_step (emb g) ⟨m, hm'⟩ j
          simp_rw [h1]
          rw [Finset.sum_eq_single (g ⟨m, hm'⟩)]
          · simp [emb, stepVec]
          · intro j _ hj; simp [emb, stepVec, hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_sub_distrib] at hstep
        push_cast
        linarith
    intro a b hab
    have h1 := hsum a
    have h2 := hsum b
    rw [hab] at h1
    apply Fin.ext
    omega
  calc k ^ n = (Finset.univ : Finset (Fin n → Fin k)).card := by simp
    _ = ((Finset.univ : Finset (Fin n → Fin k)).image emb).card :=
        (Finset.card_image_of_injective _ hemb_inj).symm
    _ ≤ (sawFinset n k).card := by
        apply Finset.card_le_card
        intro u hu
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hu
        exact hemb_mem g

private lemma f_pos {n k : ℕ} (hk : 1 ≤ k) : 0 < f n k :=
  lt_of_lt_of_le (pow_pos (by omega) n) (pow_le_f n k)

private lemma f_submul (n m k : ℕ) : f (n + m) k ≤ f n k * f m k := by
  classical
  rw [← card_sawFinset_eq_f, ← card_sawFinset_eq_f, ← card_sawFinset_eq_f]
  let split : (Fin (n + m) → Step k) → (Fin n → Step k) × (Fin m → Step k) :=
    fun u => (fun i => u ⟨i.val, by omega⟩, fun j => u ⟨n + j.val, by omega⟩)
  have hsplit_inj : Function.Injective split := by
    intro u₁ u₂ h
    funext ⟨i, hi⟩
    by_cases hlt : i < n
    · exact congrFun (congrArg Prod.fst h) ⟨i, hlt⟩
    · have h2 : u₁ ⟨n + (i - n), by omega⟩ = u₂ ⟨n + (i - n), by omega⟩ :=
        congrFun (congrArg Prod.snd h) ⟨i - n, by omega⟩
      have heq : (⟨n + (i - n), by omega⟩ : Fin (n + m)) = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
      rwa [heq] at h2
  have hsplit_mem : ∀ u ∈ sawFinset (n + m) k, split u ∈ sawFinset n k ×ˢ sawFinset m k := by
    intro u hu
    simp only [sawFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_product, sawFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro a b hab
      have htake : ∀ i : Fin (n + 1),
          (List.ofFn (split u).1).take i.val = (List.ofFn u).take i.val := by
        intro i
        apply List.ext_getElem
        · simp [Nat.min_eq_left (Nat.le_of_lt_succ i.isLt),
                Nat.min_eq_left (show i.val ≤ n + m by omega)]
        · intro t ht1 ht2
          simp [split]
      have hwa : walkOf (split u).1 a = walkOf u ⟨a.val, by omega⟩ := by
        simp only [walkOf, htake]
      have hwb : walkOf (split u).1 b = walkOf u ⟨b.val, by omega⟩ := by
        simp only [walkOf, htake]
      rw [hwa, hwb] at hab
      exact Fin.ext (by simpa using congrArg Fin.val (hu hab))
    · intro a b hab
      have hshift : ∀ i : Fin (m + 1),
          walkOf u ⟨n + i.val, by omega⟩ =
            walkOf u ⟨n, by omega⟩ + walkOf (split u).2 i := by
        intro i
        simp only [walkOf]
        have hlist : (List.ofFn u).take (n + i.val) =
            (List.ofFn u).take n ++ (List.ofFn (split u).2).take i.val := by
          apply List.ext_getElem
          · simp [Nat.min_eq_left (show n + i.val ≤ n + m by omega),
                  Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)]
          · intro t ht1 ht2
            simp only [List.getElem_take, List.getElem_ofFn]
            by_cases htn : t < n
            · rw [List.getElem_append_left (by simp; omega)]
              simp
            · rw [List.getElem_append_right (by simp; omega)]
              have hlen : ((List.ofFn u).take n).length = n := by simp
              have ht_lt : t < n + i.val := by
                simp only [List.length_take, List.length_ofFn] at ht1
                omega
              simp only [hlen, List.getElem_take, List.getElem_ofFn, split]
              congr 1; apply Fin.ext; dsimp only; omega
        rw [hlist, posList_append_eq]
      have heq : walkOf u ⟨n + a.val, by omega⟩ = walkOf u ⟨n + b.val, by omega⟩ := by
        rw [hshift a, hshift b, hab]
      have hval : n + a.val = n + b.val := by simpa using congrArg Fin.val (hu heq)
      exact Fin.ext (by omega)
  calc (sawFinset (n + m) k).card
      = ((sawFinset (n + m) k).image split).card :=
        (Finset.card_image_of_injective _ hsplit_inj).symm
    _ ≤ (sawFinset n k ×ˢ sawFinset m k).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        exact hsplit_mem u hu
    _ = (sawFinset n k).card * (sawFinset m k).card := Finset.card_product _ _

private lemma tendsto_connective {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (C k)) := by
  have hsub : Subadditive (fun n : ℕ => Real.log (f n k : ℝ)) := by
    intro n m
    have hfn : (0 : ℝ) < f n k := by exact_mod_cast f_pos (n := n) hk
    have hfm : (0 : ℝ) < f m k := by exact_mod_cast f_pos (n := m) hk
    have hfnm : (0 : ℝ) < f (n + m) k := by exact_mod_cast f_pos (n := n + m) hk
    rw [← Real.log_mul hfn.ne' hfm.ne']
    apply Real.log_le_log hfnm
    exact_mod_cast f_submul n m k
  have hbdd : BddBelow (Set.range (fun n : ℕ => Real.log (f n k : ℝ) / (n : ℝ))) := by
    refine ⟨min 0 (Real.log (k : ℝ)), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · subst hn; simp
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hpow : (k : ℝ) ^ n ≤ (f n k : ℝ) := by exact_mod_cast pow_le_f n k
      have hlog : Real.log ((k : ℝ) ^ n) ≤ Real.log (f n k : ℝ) :=
        Real.log_le_log (pow_pos hk0 n) hpow
      rw [Real.log_pow] at hlog
      have hdiv : Real.log (k : ℝ) ≤ Real.log (f n k : ℝ) / (n : ℝ) :=
        (le_div_iff₀ hn0).mpr (by linarith)
      exact le_trans (min_le_right _ _) hdiv
  have hlim_log := hsub.tendsto_lim hbdd
  have hlim_exp : Tendsto (fun n : ℕ => Real.exp (Real.log (f n k : ℝ) / (n : ℝ)))
      atTop (𝓝 (Real.exp hsub.lim)) :=
    (Real.continuous_exp.tendsto _).comp hlim_log
  have hlim : Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (Real.exp hsub.lim)) := by
    refine hlim_exp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hfn : (0 : ℝ) < f n k := by exact_mod_cast f_pos (n := n) hk
    rw [Real.rpow_def_of_pos hfn, mul_one_div]
  have hCeq : C k = Real.exp hsub.lim := hlim.limUnder_eq
  rwa [hCeq]

/-! ## Section 2: 3-state 4-cycle-free automaton upper bound -/

private def walkState {n k : ℕ} (u : Fin (n + 2) → Step k) : Fin 3 :=
  if u (Fin.last (n + 1)) = u ⟨n, by omega⟩ then 0
  else if h : 1 ≤ n then
    if u (Fin.last (n + 1)) = opp (u ⟨n - 1, by omega⟩) then 2 else 1
  else 1

private noncomputable def stateWt (k : ℕ) : Fin 3 → ℝ
  | 0 => 1 + 1 / (2 * (k : ℝ) ^ 2)
  | 1 => 1
  | 2 => 1 - 1 / (2 * (k : ℝ))

private lemma stateWt_ge_half {k : ℕ} (hk : 2 ≤ k) (s : Fin 3) : (1 / 2 : ℝ) ≤ stateWt k s := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  fin_cases s
  · simp only [stateWt]
    have : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) ^ 2) := by positivity
    linarith
  · simp only [stateWt]; norm_num
  · simp only [stateWt]
    have h1 : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

private lemma saw_no_rev {n k : ℕ} {u : Fin n → Step k} (hu : Function.Injective (walkOf u))
    (i : ℕ) (hi : i + 1 < n) : u ⟨i + 1, hi⟩ ≠ opp (u ⟨i, by omega⟩) := by
  intro heq
  have hwalk : walkOf u ⟨i + 2, by omega⟩ = walkOf u ⟨i, by omega⟩ := by
    funext j
    have h1 := walkOf_step u ⟨i, by omega⟩ j
    have h2 := walkOf_step u ⟨i + 1, hi⟩ j
    have h3 : stepVec (u ⟨i + 1, hi⟩) j = - stepVec (u ⟨i, by omega⟩) j := by
      rw [heq, stepVec_opp]
    change walkOf u ⟨i + 1, by omega⟩ j - walkOf u ⟨i, by omega⟩ j = _ at h1
    change walkOf u ⟨i + 2, by omega⟩ j - walkOf u ⟨i + 1, by omega⟩ j = _ at h2
    linarith
  have hval : i + 2 = i := by simpa using congrArg Fin.val (hu hwalk)
  omega

private lemma saw_no_four_cycle {n k : ℕ} {u : Fin n → Step k} (hu : Function.Injective (walkOf u))
    (i : ℕ) (hi : i + 3 < n)
    (h2 : u ⟨i + 2, by omega⟩ = opp (u ⟨i, by omega⟩)) :
    u ⟨i + 3, hi⟩ ≠ opp (u ⟨i + 1, by omega⟩) := by
  intro h3
  have hwalk : walkOf u ⟨i + 4, by omega⟩ = walkOf u ⟨i, by omega⟩ := by
    funext j
    have s0 := walkOf_step u ⟨i, by omega⟩ j
    have s1 := walkOf_step u ⟨i + 1, by omega⟩ j
    have s2 := walkOf_step u ⟨i + 2, by omega⟩ j
    have s3 := walkOf_step u ⟨i + 3, hi⟩ j
    have hv2 : stepVec (u ⟨i + 2, by omega⟩) j = - stepVec (u ⟨i, by omega⟩) j := by
      rw [h2, stepVec_opp]
    have hv3 : stepVec (u ⟨i + 3, hi⟩) j = - stepVec (u ⟨i + 1, by omega⟩) j := by
      rw [h3, stepVec_opp]
    change walkOf u ⟨i + 1, by omega⟩ j - walkOf u ⟨i, by omega⟩ j = _ at s0
    change walkOf u ⟨i + 2, by omega⟩ j - walkOf u ⟨i + 1, by omega⟩ j = _ at s1
    change walkOf u ⟨i + 3, by omega⟩ j - walkOf u ⟨i + 2, by omega⟩ j = _ at s2
    change walkOf u ⟨i + 4, by omega⟩ j - walkOf u ⟨i + 3, by omega⟩ j = _ at s3
    linarith
  have hval : i + 4 = i := by simpa using congrArg Fin.val (hu hwalk)
  omega

private noncomputable def sawWeight (k n : ℕ) : ℝ :=
  ∑ u ∈ sawFinset (n + 2) k, stateWt k (walkState u)

private lemma saw_init_mem {n k : ℕ} {u : Fin (n + 3) → Step k}
    (hu : u ∈ sawFinset (n + 3) k) : Fin.init u ∈ sawFinset (n + 2) k := by
  classical
  simp only [sawFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  intro a b hab
  have htake : ∀ i : Fin (n + 3),
      (List.ofFn (Fin.init u)).take i.val = (List.ofFn u).take i.val := by
    intro i
    apply List.ext_getElem
    · simp only [List.length_take, List.length_ofFn]; omega
    · intro t ht1 ht2
      simp only [List.getElem_take, List.getElem_ofFn, Fin.init]; rfl
  have ha : walkOf (Fin.init u) a = walkOf u a.castSucc := by
    simp only [walkOf, Fin.val_castSucc, htake]
  have hb : walkOf (Fin.init u) b = walkOf u b.castSucc := by
    simp only [walkOf, Fin.val_castSucc, htake]
  rw [ha, hb] at hab
  exact Fin.ext (by simpa using congrArg Fin.val (hu hab))

private lemma snoc_init_last {n : ℕ} {α : Type*} (u : Fin (n + 1) → α) :
    Fin.snoc (Fin.init u) (u (Fin.last n)) = u :=
  Fin.snoc_init_self u

private lemma walkState_snoc {n k : ℕ} (v : Fin (n + 2) → Step k) (s : Step k) :
    walkState (Fin.snoc v s) =
      if s = v (Fin.last (n + 1)) then 0
      else if s = opp (v ⟨n, by omega⟩) then 2 else 1 := by
  unfold walkState
  have hlast : (Fin.snoc v s : Fin (n + 3) → Step k) (Fin.last (n + 2)) = s := by simp
  have hprev : (Fin.snoc v s : Fin (n + 3) → Step k) ⟨n + 1, by omega⟩ = v (Fin.last (n + 1)) := by
    have : (⟨n + 1, by omega⟩ : Fin (n + 3)) = (Fin.last (n + 1)).castSucc := by
      apply Fin.ext; simp
    rw [this, Fin.snoc_castSucc]
  have hprev2 : (Fin.snoc v s : Fin (n + 3) → Step k) ⟨n, by omega⟩ = v ⟨n, by omega⟩ := by
    have : (⟨n, by omega⟩ : Fin (n + 3)) = (⟨n, by omega⟩ : Fin (n + 2)).castSucc := by
      apply Fin.ext; simp
    rw [this, Fin.snoc_castSucc]
  simp only [hlast, hprev, Nat.add_sub_cancel, show (1 : ℕ) ≤ n + 1 by omega, ↓reduceDIte, hprev2]

private lemma card_step (k : ℕ) : Fintype.card (Step k) = 2 * k := by
  simp [Step]; ring

private lemma sawWeight_step {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    sawWeight k (n + 1) ≤ (2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) + 2 / (k : ℝ) ^ 2) * sawWeight k n := by
  classical
  set μ : ℝ := 2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) + 2 / (k : ℝ) ^ 2
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  -- Fiber sum by Fin.init
  have hfib : sawWeight k (n + 1) =
      ∑ v ∈ sawFinset (n + 2) k,
        ∑ s ∈ Finset.univ.filter (fun s : Step k => Fin.snoc v s ∈ sawFinset (n + 3) k),
          stateWt k (walkState (Fin.snoc v s)) := by
    unfold sawWeight
    rw [← Finset.sum_fiberwise_of_maps_to (g := Fin.init) (t := sawFinset (n + 2) k)
      (fun u hu => saw_init_mem hu)]
    apply Finset.sum_congr rfl
    intro v _
    refine Finset.sum_bij (fun u _ => u (Fin.last (n + 2))) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hsnoc : Fin.snoc v (u (Fin.last (n + 2))) = u := by
        rw [← hu.2]; exact Fin.snoc_init_self u
      rw [hsnoc]
      exact hu.1
    · intro u₁ hu₁ u₂ hu₂ hlast
      simp only [Finset.mem_filter] at hu₁ hu₂
      rw [← Fin.snoc_init_self u₁, ← Fin.snoc_init_self u₂, hu₁.2, hu₂.2, hlast]
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨Fin.snoc v s, Finset.mem_filter.mpr ⟨hs, by simp⟩, by simp⟩
    · intro u hu
      simp only [Finset.mem_filter] at hu
      have hsnoc : Fin.snoc v (u (Fin.last (n + 2))) = u := by
        rw [← hu.2]; exact Fin.snoc_init_self u
      rw [hsnoc]
  rw [hfib]
  unfold sawWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  have hv_inj : Function.Injective (walkOf v) :=
    (Finset.mem_filter.mp hv).2
  set lastS : Step k := v (Fin.last (n + 1))
  set prevS : Step k := v ⟨n, by omega⟩
  set A : Finset (Step k) := Finset.univ.filter (fun s : Step k => Fin.snoc v s ∈ sawFinset (n + 3) k)
  have hno_opp_last : opp lastS ∉ A := by
    intro hmem
    have hinj : Function.Injective (walkOf (Fin.snoc v (opp lastS))) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).2).2
    have hnr := saw_no_rev hinj (n + 1) (by omega)
    have h1 : (Fin.snoc v (opp lastS) : Fin (n + 3) → Step k) ⟨n + 2, by omega⟩ = opp lastS := by
      change (Fin.snoc v (opp lastS) : Fin (n + 3) → Step k) (Fin.last (n + 2)) = opp lastS; simp
    have h2 : (Fin.snoc v (opp lastS) : Fin (n + 3) → Step k) ⟨n + 1, by omega⟩ = lastS := by
      have : (⟨n + 1, by omega⟩ : Fin (n + 3)) = (Fin.last (n + 1)).castSucc := by apply Fin.ext; simp
      rw [this, Fin.snoc_castSucc]
    exact hnr (by rw [h1, h2])
  have hA_sub_opp : A ⊆ Finset.univ.erase (opp lastS) := by
    intro s hs
    exact Finset.mem_erase.mpr ⟨fun heq => hno_opp_last (heq ▸ hs), Finset.mem_univ _⟩
  have hwt_nonneg : ∀ s : Step k, 0 ≤ stateWt k (walkState (Fin.snoc v s)) :=
    fun s => le_trans (by norm_num) (stateWt_ge_half hk _)
  have hsum_le : ∀ T : Finset (Step k), A ⊆ T →
      ∑ s ∈ A, stateWt k (walkState (Fin.snoc v s)) ≤
        ∑ s ∈ T, stateWt k (walkState (Fin.snoc v s)) :=
    fun T hAT => Finset.sum_le_sum_of_subset_of_nonneg hAT (fun s _ _ => hwt_nonneg s)
  -- Case split on walkState v
  by_cases hS : lastS = prevS
  · -- State 0 (Straight): walkState v = 0
    have hst : walkState v = 0 := by simp [walkState, lastS, prevS, hS]
    rw [hst]
    have hT : ∑ s ∈ Finset.univ.erase (opp lastS), stateWt k (walkState (Fin.snoc v s)) =
        stateWt k 0 + (2 * k - 2 : ℕ) * stateWt k 1 := by
      have hlast_mem : lastS ∈ Finset.univ.erase (opp lastS) :=
        Finset.mem_erase.mpr ⟨(opp_ne lastS).symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hlast_mem]
      have hval0 : walkState (Fin.snoc v lastS) = 0 := by
        rw [walkState_snoc]; simp [lastS]
      rw [hval0]
      congr 1
      have hconst : ∀ s ∈ (Finset.univ.erase (opp lastS)).erase lastS,
          stateWt k (walkState (Fin.snoc v s)) = stateWt k 1 := by
        intro s hs
        have hs1 : s ≠ lastS := (Finset.mem_erase.mp hs).1
        have hs2 : s ≠ opp lastS := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        rw [walkState_snoc]
        simp only [lastS, prevS] at hs1 hs2 hS ⊢
        rw [if_neg hs1, if_neg (by rw [← hS]; exact hs2)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      norm_cast
      rw [Finset.card_erase_of_mem hlast_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, card_step]
      omega
    have hle := (hsum_le _ hA_sub_opp).trans_eq hT
    refine hle.trans ?_
    have hcast : ((2 * k - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
      have : 2 ≤ 2 * k := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hcast]
    simp only [stateWt, μ]
    have hdiff : (2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) + 2 / (k : ℝ) ^ 2) *
        (1 + 1 / (2 * (k : ℝ) ^ 2)) - (1 + 1 / (2 * (k : ℝ) ^ 2) + (2 * (k : ℝ) - 2) * 1) =
        (2 * (k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 2 - (k : ℝ) + 4) / (4 * (k : ℝ) ^ 4) := by
      field_simp; ring
    have hpos : 0 ≤ (2 * (k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 2 - (k : ℝ) + 4) / (4 * (k : ℝ) ^ 4) := by
      apply div_nonneg _ (by positivity)
      nlinarith
    linarith
  · -- lastS ≠ prevS, and also lastS ≠ opp prevS (no reversal in v)
    have hne_opp : lastS ≠ opp prevS := by
      have hnr := saw_no_rev hv_inj n (by omega)
      exact hnr
    have hopp_ne_last : opp prevS ≠ lastS := hne_opp.symm
    have hopp_ne_opplast : opp prevS ≠ opp lastS := fun h => hS (opp_injective h).symm
    by_cases hD : ∃ hn : 1 ≤ n, lastS = opp (v ⟨n - 1, by omega⟩)
    · -- State 2 (Danger): walkState v = 2
      obtain ⟨hn, hlastD⟩ := hD
      have hst : walkState v = 2 := by
        unfold walkState
        rw [if_neg hS, dif_pos hn, if_pos hlastD]
      rw [hst]
      -- Also opp prevS ∉ A because it closes a 4-cycle!
      have hno_opp_prev : opp prevS ∉ A := by
        intro hmem
        have hinj : Function.Injective (walkOf (Fin.snoc v (opp prevS))) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).2).2
        have h4 := saw_no_four_cycle hinj (n - 1) (by omega) (by
          have ha : (⟨n - 1 + 2, by omega⟩ : Fin (n + 3)) = (Fin.last (n + 1)).castSucc := by
            apply Fin.ext; simp; omega
          have hb : (⟨n - 1, by omega⟩ : Fin (n + 3)) = (⟨n - 1, by omega⟩ : Fin (n + 2)).castSucc := by
            apply Fin.ext; simp
          rw [ha, hb, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hlastD)
        have hc : (⟨n - 1 + 3, by omega⟩ : Fin (n + 3)) = Fin.last (n + 2) := by
          apply Fin.ext; simp; omega
        have hd : (⟨n - 1 + 1, by omega⟩ : Fin (n + 3)) = (⟨n, by omega⟩ : Fin (n + 2)).castSucc := by
          apply Fin.ext; simp; omega
        rw [hc, hd, Fin.snoc_last, Fin.snoc_castSucc] at h4
        exact h4 rfl
      set T := (Finset.univ.erase (opp lastS)).erase (opp prevS)
      have hAT : A ⊆ T := by
        intro s hs
        exact Finset.mem_erase.mpr ⟨fun heq => hno_opp_prev (heq ▸ hs), hA_sub_opp hs⟩
      have hlast_mem : lastS ∈ T :=
        Finset.mem_erase.mpr ⟨hopp_ne_last.symm,
          Finset.mem_erase.mpr ⟨(opp_ne lastS).symm, Finset.mem_univ _⟩⟩
      have hT : ∑ s ∈ T, stateWt k (walkState (Fin.snoc v s)) =
          stateWt k 0 + (2 * k - 3 : ℕ) * stateWt k 1 := by
        rw [← Finset.add_sum_erase _ _ hlast_mem]
        have hval0 : walkState (Fin.snoc v lastS) = 0 := by
          rw [walkState_snoc]; simp [lastS]
        rw [hval0]
        congr 1
        have hconst : ∀ s ∈ T.erase lastS,
            stateWt k (walkState (Fin.snoc v s)) = stateWt k 1 := by
          intro s hs
          have hs1 : s ≠ lastS := (Finset.mem_erase.mp hs).1
          have hs2 : s ≠ opp prevS := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
          rw [walkState_snoc]
          simp only [lastS, prevS] at hs1 hs2 ⊢
          rw [if_neg hs1, if_neg hs2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        norm_cast
        have hmem2 : opp prevS ∈ Finset.univ.erase (opp lastS) :=
          Finset.mem_erase.mpr ⟨hopp_ne_opplast, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hlast_mem, Finset.card_erase_of_mem hmem2,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_step]
        omega
      have hle := (hsum_le _ hAT).trans_eq hT
      refine hle.trans ?_
      have hcast : ((2 * k - 3 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
        have : 3 ≤ 2 * k := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hcast]
      simp only [stateWt, μ]
      have hdiff : (2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) + 2 / (k : ℝ) ^ 2) *
          (1 - 1 / (2 * (k : ℝ))) - (1 + 1 / (2 * (k : ℝ) ^ 2) + (2 * (k : ℝ) - 3) * 1) =
          (7 * (k : ℝ) - 4) / (4 * (k : ℝ) ^ 3) := by
        field_simp; ring
      have hpos : 0 ≤ (7 * (k : ℝ) - 4) / (4 * (k : ℝ) ^ 3) := by
        apply div_nonneg _ (by positivity)
        linarith
      linarith
    · -- State 1 (Turn, non-danger): walkState v = 1
      have hst : walkState v = 1 := by
        unfold walkState
        rw [if_neg hS]
        split_ifs with hn hlastD
        · exact (hD ⟨hn, hlastD⟩).elim
        · rfl
        · rfl
      rw [hst]
      set T := Finset.univ.erase (opp lastS)
      have hlast_mem : lastS ∈ T := Finset.mem_erase.mpr ⟨(opp_ne lastS).symm, Finset.mem_univ _⟩
      have hopp_mem : opp prevS ∈ T.erase lastS :=
        Finset.mem_erase.mpr ⟨hopp_ne_last,
          Finset.mem_erase.mpr ⟨hopp_ne_opplast, Finset.mem_univ _⟩⟩
      have hT : ∑ s ∈ T, stateWt k (walkState (Fin.snoc v s)) =
          stateWt k 0 + stateWt k 2 + (2 * k - 3 : ℕ) * stateWt k 1 := by
        rw [← Finset.add_sum_erase _ _ hlast_mem, ← Finset.add_sum_erase _ _ hopp_mem, ← add_assoc]
        have hval0 : walkState (Fin.snoc v lastS) = 0 := by
          rw [walkState_snoc]; simp [lastS]
        have hval2 : walkState (Fin.snoc v (opp prevS)) = 2 := by
          rw [walkState_snoc]; simp [lastS, prevS, hopp_ne_last]
        rw [hval0, hval2]
        congr 1
        have hconst : ∀ s ∈ (T.erase lastS).erase (opp prevS),
            stateWt k (walkState (Fin.snoc v s)) = stateWt k 1 := by
          intro s hs
          have hs2 : s ≠ opp prevS := (Finset.mem_erase.mp hs).1
          have hs1 : s ≠ lastS := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
          rw [walkState_snoc]
          simp only [lastS, prevS] at hs1 hs2 ⊢
          rw [if_neg hs1, if_neg hs2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        norm_cast
        rw [Finset.card_erase_of_mem hopp_mem, Finset.card_erase_of_mem hlast_mem,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_step]
        omega
      have hle := (hsum_le _ hA_sub_opp).trans_eq hT
      refine hle.trans ?_
      have hcast : ((2 * k - 3 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
        have : 3 ≤ 2 * k := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hcast]
      simp only [stateWt, μ]
      have hdiff : (2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) + 2 / (k : ℝ) ^ 2) * 1 -
          (1 + 1 / (2 * (k : ℝ) ^ 2) + (1 - 1 / (2 * (k : ℝ))) + (2 * (k : ℝ) - 3) * 1) =
          3 / (2 * (k : ℝ) ^ 2) := by
        field_simp; ring
      have : (0 : ℝ) ≤ 3 / (2 * (k : ℝ) ^ 2) := by positivity
      linarith

private lemma connective_upper_bound {k : ℕ} (hk : 2 ≤ k) :
    C k ≤ 2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) + 2 / (k : ℝ) ^ 2 := by
  set μ : ℝ := 2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) + 2 / (k : ℝ) ^ 2
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hμ1 : (1 : ℝ) ≤ μ := by
    have h1 : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : (0 : ℝ) ≤ 2 / (k : ℝ) ^ 2 := by positivity
    simp only [μ]; linarith
  have hμ0 : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  have hW_pow : ∀ n : ℕ, sawWeight k n ≤ sawWeight k 0 * μ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc sawWeight k (n + 1)
          ≤ μ * sawWeight k n := sawWeight_step hk n
        _ ≤ μ * (sawWeight k 0 * μ ^ n) := mul_le_mul_of_nonneg_left ih hμ0.le
        _ = sawWeight k 0 * μ ^ (n + 1) := by ring
  have hW0_pos : 0 < sawWeight k 0 := by
    have hne : (sawFinset 2 k).Nonempty := by
      rw [← Finset.card_pos, card_sawFinset_eq_f]
      exact f_pos (by omega)
    calc (0 : ℝ) < (1 / 2 : ℝ) * (sawFinset 2 k).card := by
          have : 0 < (sawFinset 2 k).card := Finset.card_pos.mpr hne
          positivity
      _ = ∑ _u ∈ sawFinset 2 k, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ u ∈ sawFinset 2 k, stateWt k (walkState u) :=
          Finset.sum_le_sum (fun u _ => stateWt_ge_half hk _)
  have hf_le : ∀ n : ℕ, 2 ≤ n → (f n k : ℝ) ≤ (2 * sawWeight k 0) * μ ^ n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hcard : (1 / 2 : ℝ) * (f (m + 2) k : ℝ) ≤ sawWeight k m := by
      unfold sawWeight
      rw [← card_sawFinset_eq_f]
      calc (1 / 2 : ℝ) * ((sawFinset (m + 2) k).card : ℝ)
          = ∑ _u ∈ sawFinset (m + 2) k, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ u ∈ sawFinset (m + 2) k, stateWt k (walkState u) :=
            Finset.sum_le_sum (fun u _ => stateWt_ge_half hk _)
    have hpow : μ ^ m ≤ μ ^ (m + 2) := pow_le_pow_right₀ hμ1 (by omega)
    have h1 : (f (m + 2) k : ℝ) ≤ 2 * sawWeight k m := by linarith
    calc (f (m + 2) k : ℝ) ≤ 2 * (sawWeight k 0 * μ ^ m) := by linarith [hW_pow m]
      _ = (2 * sawWeight k 0) * μ ^ m := by ring
      _ ≤ (2 * sawWeight k 0) * μ ^ (m + 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have hlim := tendsto_connective (show 1 ≤ k by omega)
  have hbase : (0 : ℝ) < 2 * sawWeight k 0 := by positivity
  have hp : Tendsto (fun n : ℕ => (2 * sawWeight k 0) ^ (1 / (n : ℝ)) * μ) atTop (𝓝 (1 * μ)) := by
    have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => (2 * sawWeight k 0) ^ (1 / (n : ℝ))) atTop
        (𝓝 ((2 * sawWeight k 0) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hbase.ne').tendsto.comp h0
    rw [Real.rpow_zero] at h1
    exact h1.mul_const μ
  rw [one_mul] at hp
  refine le_of_tendsto_of_tendsto hlim hp ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : n ≠ 0 := by omega
  calc (f n k : ℝ) ^ (1 / (n : ℝ))
      ≤ ((2 * sawWeight k 0) * μ ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (hf_le n hn) (by positivity)
    _ = (2 * sawWeight k 0) ^ (1 / (n : ℝ)) * μ := by
        rw [Real.mul_rpow hbase.le (pow_nonneg hμ0.le _), one_div,
          Real.pow_rpow_inv_natCast hμ0.le hn0]

/-! ## Section 3: Non-reversing walks and last-visit chronological loop erasure -/

private def isNonRev {k : ℕ} : List (Step k) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (b ≠ opp a) && isNonRev (b :: rest)

private lemma isNonRev_cons_cons {k : ℕ} (a b : Step k) (rest : List (Step k)) :
    isNonRev (a :: b :: rest) = true ↔ b ≠ opp a ∧ isNonRev (b :: rest) = true := by
  simp [isNonRev]

private lemma isNonRev_take {k : ℕ} : ∀ (u : List (Step k)) (t : ℕ),
    isNonRev u = true → isNonRev (u.take t) = true
  | [], _, _ => by simp [isNonRev]
  | [_], t, _ => by cases t <;> simp [isNonRev]
  | a :: b :: rest, t, h => by
    rw [isNonRev_cons_cons] at h
    match t with
    | 0 => simp [isNonRev]
    | 1 => simp [isNonRev]
    | t + 2 =>
      simp only [List.take_succ_cons]
      rw [isNonRev_cons_cons]
      exact ⟨h.1, isNonRev_take (b :: rest) (t + 1) h.2⟩

private lemma isNonRev_drop {k : ℕ} : ∀ (u : List (Step k)) (t : ℕ),
    isNonRev u = true → isNonRev (u.drop t) = true
  | [], _, _ => by simp [isNonRev]
  | [_], t, _ => by cases t <;> simp [isNonRev]
  | a :: b :: rest, t, h => by
    rw [isNonRev_cons_cons] at h
    match t with
    | 0 => simpa [isNonRev_cons_cons] using h
    | t + 1 =>
      simp only [List.drop_succ_cons]
      exact isNonRev_drop (b :: rest) t h.2

private def nrFinset (n k : ℕ) : Finset (Fin n → Step k) :=
  Finset.univ.filter (fun u => isNonRev (List.ofFn u) = true)

private def nrClosedFinset (n k : ℕ) : Finset (Fin n → Step k) :=
  (nrFinset n k).filter (fun u => posList (List.ofFn u) = 0)

private lemma isNonRev_ofFn_snoc {n k : ℕ} (v : Fin (n + 1) → Step k) (s : Step k) :
    isNonRev (List.ofFn (Fin.snoc v s)) = true ↔
      isNonRev (List.ofFn v) = true ∧ s ≠ opp (v (Fin.last n)) := by
  have hsnoc : List.ofFn (Fin.snoc v s) = List.ofFn v ++ [s] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      by_cases hlt : i < n + 1
      · rw [List.getElem_append_left (by simpa using hlt)]
        simp only [List.getElem_ofFn]
        have : (⟨i, by omega⟩ : Fin (n + 2)) = (⟨i, hlt⟩ : Fin (n + 1)).castSucc := by
          apply Fin.ext; simp
        rw [this, Fin.snoc_castSucc]
      · have hi_eq : i = n + 1 := by simp at hi1; omega
        subst hi_eq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton, List.getElem_ofFn]
        change (Fin.snoc v s : Fin (n + 2) → Step k) (Fin.last (n + 1)) = s; simp
  rw [hsnoc]
  have hgen : ∀ (l : List (Step k)) (hl : l ≠ []),
      isNonRev (l ++ [s]) = true ↔ isNonRev l = true ∧ s ≠ opp (l.getLast hl) := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons a rest ih =>
      intro _
      cases rest with
      | nil =>
        simp [isNonRev]
      | cons b rest' =>
        simp only [List.cons_append, isNonRev_cons_cons, List.getLast_cons_cons]
        have hih := ih (List.cons_ne_nil b rest')
        rw [List.cons_append] at hih
        rw [hih]
        tauto
  have hne : List.ofFn v ≠ [] := by simp
  rw [hgen (List.ofFn v) hne]
  have hlast : (List.ofFn v).getLast hne = v (Fin.last n) := by
    rw [List.getLast_eq_getElem]
    simp only [List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn, Fin.last]
  rw [hlast]

private lemma card_nrFinset {k : ℕ} (hk : 1 ≤ k) :
    ∀ n : ℕ, (nrFinset (n + 1) k).card = 2 * k * (2 * k - 1) ^ n
  | 0 => by
    have hall : nrFinset 1 k = Finset.univ := by
      ext u
      simp [nrFinset, List.ofFn_succ, isNonRev]
    rw [hall, Finset.card_univ, Fintype.card_fun, card_step]
    simp
  | n + 1 => by
    have hfib : (nrFinset (n + 2) k).card =
        ∑ v ∈ nrFinset (n + 1) k,
          (Finset.univ.filter (fun s : Step k => s ≠ opp (v (Fin.last n)))).card := by
      have hmaps : ∀ u ∈ nrFinset (n + 2) k, Fin.init u ∈ nrFinset (n + 1) k := by
        intro u hu
        simp only [nrFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [← Fin.snoc_init_self u, isNonRev_ofFn_snoc] at hu
        exact hu.1
      have h1 : (nrFinset (n + 2) k).card =
          ∑ v ∈ nrFinset (n + 1) k,
            ((nrFinset (n + 2) k).filter (fun u => Fin.init u = v)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext u
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hu; exact ⟨Fin.init u, hmaps u hu, hu, rfl⟩
          · rintro ⟨_, _, hu, _⟩; exact hu
        · intro v₁ _ v₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
      rw [h1]
      apply Finset.sum_congr rfl
      intro v hv
      have hv_nr : isNonRev (List.ofFn v) = true := (Finset.mem_filter.mp hv).2
      refine Finset.card_bij (fun u _ => u (Fin.last (n + 1))) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have hu_nr : isNonRev (List.ofFn u) = true := (Finset.mem_filter.mp hu.1).2
        rw [← Fin.snoc_init_self u, hu.2, isNonRev_ofFn_snoc] at hu_nr
        exact hu_nr.2
      · intro u₁ hu₁ u₂ hu₂ hlast
        simp only [Finset.mem_filter] at hu₁ hu₂
        rw [← Fin.snoc_init_self u₁, ← Fin.snoc_init_self u₂, hu₁.2, hu₂.2, hlast]
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨Fin.snoc v s, Finset.mem_filter.mpr ⟨?_, by simp⟩, by simp⟩
        simp only [nrFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (isNonRev_ofFn_snoc v s).mpr ⟨hv_nr, hs⟩
    rw [hfib]
    have hconst : ∀ v ∈ nrFinset (n + 1) k,
        (Finset.univ.filter (fun s : Step k => s ≠ opp (v (Fin.last n)))).card = 2 * k - 1 := by
      intro v _
      have heq : Finset.univ.filter (fun s : Step k => s ≠ opp (v (Fin.last n))) =
          Finset.univ.erase (opp (v (Fin.last n))) := by
        ext s; simp
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_step]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_nrFinset hk n]
    ring

-- Last-visit chronological loop erasure on List (Step k)
private def lastZero {k : ℕ} (u : List (Step k)) : ℕ :=
  ((Finset.range (u.length + 1)).filter (fun t => posList (u.take t) = 0)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp [posList_nil]⟩⟩

private lemma lastZero_le {k : ℕ} (u : List (Step k)) : lastZero u ≤ u.length := by
  have hmem := Finset.max'_mem
    ((Finset.range (u.length + 1)).filter (fun t => posList (u.take t) = 0))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp [posList_nil]⟩⟩
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)

private lemma posList_take_lastZero {k : ℕ} (u : List (Step k)) :
    posList (u.take (lastZero u)) = 0 := by
  have hmem := Finset.max'_mem
    ((Finset.range (u.length + 1)).filter (fun t => posList (u.take t) = 0))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp [posList_nil]⟩⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma lastZero_max {k : ℕ} (u : List (Step k)) {t : ℕ} (ht : t ≤ u.length)
    (hpos : posList (u.take t) = 0) : t ≤ lastZero u := by
  apply Finset.le_max'
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht), hpos⟩

private def decomp {k : ℕ} (u : List (Step k)) : List (Step k) × List (List (Step k)) :=
  let t := lastZero u
  let loop0 := u.take t
  match hrest : u.drop t with
  | [] => ([], [loop0])
  | s :: rest' =>
    have hlt : rest'.length < u.length := by
      have hlen : (u.drop t).length = u.length - t := List.length_drop
      rw [hrest, List.length_cons] at hlen
      omega
    let p := decomp rest'
    (s :: p.1, loop0 :: p.2)
termination_by u.length

private def recomp {k : ℕ} : List (Step k) → List (List (Step k)) → List (Step k)
  | [], [g] => g
  | s :: η, g :: gs => g ++ s :: recomp η gs
  | _, _ => []

private lemma decomp_spec {k : ℕ} (u : List (Step k)) :
    recomp (decomp u).1 (decomp u).2 = u ∧
    (decomp u).2.length = (decomp u).1.length + 1 ∧
    (decomp u).1.length + ((decomp u).2.map List.length).sum = u.length ∧
    (∀ g ∈ (decomp u).2, posList g = 0 ∧ (isNonRev u = true → isNonRev g = true)) ∧
    (∀ i : ℕ, i ≤ (decomp u).1.length →
      ∃ t : ℕ, t ≤ u.length ∧ lastZero u ≤ t ∧
        (i = 0 → t = lastZero u) ∧ (0 < i → lastZero u < t) ∧
        posList ((decomp u).1.take i) = posList (u.take t)) ∧
    (∀ i j : ℕ, i < j → j ≤ (decomp u).1.length →
      posList ((decomp u).1.take i) ≠ posList ((decomp u).1.take j)) := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | h len ih =>
    subst hn
    unfold decomp
    dsimp only
    set t := lastZero u
    have ht_le : t ≤ u.length := lastZero_le u
    have hpos0 : posList (u.take t) = 0 := posList_take_lastZero u
    split
    · rename_i hdrop
      have hu_eq : u.take t = u := by
        have := List.take_append_drop t u
        rw [hdrop, List.append_nil] at this
        exact this
      refine ⟨?_, by simp, ?_, ?_, ?_, ?_⟩
      · simpa [recomp] using hu_eq
      · simp [hu_eq]
      · intro g hg
        simp only [List.mem_singleton] at hg
        subst hg
        exact ⟨hpos0, fun hnr => isNonRev_take u t hnr⟩
      · intro i hi
        simp only [List.length_nil] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact ⟨t, ht_le, le_refl _, fun _ => rfl, fun h => (Nat.lt_irrefl 0 h).elim,
          by simp [posList_nil, hpos0]⟩
      · intro i j hij hj
        simp only [List.length_nil] at hj
        omega
    · rename_i s rest' hdrop
      have hlt : rest'.length < u.length := by
        have hlen : (u.drop t).length = u.length - t := List.length_drop
        rw [hdrop, List.length_cons] at hlen
        omega
      have hu_split : u = u.take t ++ s :: rest' := by
        rw [← hdrop, List.take_append_drop]
      have hrec := ih rest'.length hlt rest' rfl
      obtain ⟨hrecomp, hlen2, hsumlen, hloops, hpref, hinj⟩ := hrec
      have htake_len : (u.take t).length = t := List.length_take_of_le ht_le
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [recomp, hrecomp]
        exact hu_split.symm
      · simp [hlen2]
      · simp only [List.length_cons, List.map_cons, List.sum_cons, htake_len]
        have hu_len : u.length = t + 1 + rest'.length := by
          have := congrArg List.length hu_split
          simp [htake_len] at this
          omega
        omega
      · intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact ⟨hpos0, fun hnr => isNonRev_take u t hnr⟩
        · refine ⟨(hloops g hg).1, fun hnr => (hloops g hg).2 ?_⟩
          have hd : isNonRev (u.drop t) = true := isNonRev_drop u t hnr
          rw [hdrop] at hd
          have hd1 := isNonRev_drop (s :: rest') 1 hd
          simpa using hd1
      · intro i hi
        cases i with
        | zero =>
          exact ⟨t, ht_le, le_refl _, fun _ => rfl, fun h => (Nat.lt_irrefl 0 h).elim,
            by simp [posList_nil, hpos0]⟩
        | succ i' =>
          have hi' : i' ≤ (decomp rest').1.length := by simpa using hi
          obtain ⟨t', ht'_le, _, _, _, ht'_pos⟩ := hpref i' hi'
          refine ⟨t + 1 + t', ?_, by omega, fun h => by omega, fun _ => by omega, ?_⟩
          · have hu_len : u.length = t + 1 + rest'.length := by
              have := congrArg List.length hu_split
              simp [htake_len] at this
              omega
            omega
          · have htake_u : u.take (t + 1 + t') = u.take t ++ s :: rest'.take t' := by
              conv_lhs => rw [hu_split]
              rw [List.take_append, htake_len]
              have h1 : t + 1 + t' - t = t' + 1 := by omega
              rw [h1, List.take_of_length_le (by omega), List.take_succ_cons]
            rw [htake_u, posList_append_eq, hpos0, zero_add]
            simp only [List.take_succ_cons]
            funext j
            rw [posList_cons, posList_cons, congrFun ht'_pos j]
      · intro i j hij hj
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            intro heq
            have hj' : j' ≤ (decomp rest').1.length := by simpa using hj
            obtain ⟨t', ht'_le, _, _, _, ht'_pos⟩ := hpref j' hj'
            have hu_len : u.length = t + 1 + rest'.length := by
              have := congrArg List.length hu_split
              simp [htake_len] at this
              omega
            have htake_u : u.take (t + 1 + t') = u.take t ++ s :: rest'.take t' := by
              conv_lhs => rw [hu_split]
              rw [List.take_append, htake_len]
              have h1 : t + 1 + t' - t = t' + 1 := by omega
              rw [h1, List.take_of_length_le (by omega), List.take_succ_cons]
            have hpos_zero : posList (u.take (t + 1 + t')) = 0 := by
              rw [htake_u, posList_append_eq, hpos0, zero_add]
              have hjs : posList (s :: rest'.take t') = posList ((s :: (decomp rest').1).take (j' + 1)) := by
                simp only [List.take_succ_cons]
                funext l; rw [posList_cons, posList_cons, congrFun ht'_pos l]
              rw [hjs, ← heq]
              simp [posList_nil]
            have hle := lastZero_max u (by omega) hpos_zero
            omega
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            intro heq
            apply hinj i' j' (by omega) (by simpa using hj)
            funext l
            have hl := congrFun heq l
            simp only [List.take_succ_cons, posList_cons] at hl
            linarith

private lemma loop_erasure_bound {k : ℕ} (N : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    let L : ℝ := ∑ ℓ ∈ Finset.range (N + 1), ((nrClosedFinset ℓ k).card : ℝ) * z ^ ℓ
    ∑ n ∈ Finset.range (N + 1), ((nrFinset n k).card : ℝ) * z ^ n ≤
      L * ∑ m ∈ Finset.range (N + 1), (f m k : ℝ) * (z * L) ^ m := by
  classical
  intro L
  -- Map each (n, u) with n ≤ N and u ∈ nrFinset n k injectively into
  -- (m, η, loops) with m ≤ N, η ∈ sawFinset m k, loops : Fin (m + 1) → Σ ℓ : Fin (N + 1), nrClosedFinset ℓ k
  let Src := (n : Fin (N + 1)) × {u : Fin n.val → Step k // u ∈ nrFinset n.val k}
  let LoopItem := (ℓ : Fin (N + 1)) × {g : Fin ℓ.val → Step k // g ∈ nrClosedFinset ℓ.val k}
  let Dst := (m : Fin (N + 1)) ×
    ({η : Fin m.val → Step k // η ∈ sawFinset m.val k} × (Fin (m.val + 1) → LoopItem))
  let toDst (x : Src) : Dst :=
    let uL := List.ofFn x.2.1
    let d := decomp uL
    have hsp := decomp_spec uL
    have hmlen : d.1.length < N + 1 := by
      have h1 : d.1.length + (d.2.map List.length).sum = uL.length := hsp.2.2.1
      have h2 : uL.length = x.1.val := List.length_ofFn
      omega
    let m : Fin (N + 1) := ⟨d.1.length, hmlen⟩
    let η : Fin m.val → Step k := fun i => d.1.get i
    have hη_ofFn : List.ofFn η = d.1 := List.ofFn_get d.1
    have hη_saw : η ∈ sawFinset m.val k := by
      simp only [sawFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact hsp.2.2.2.2.2 a.val b.val hlt (Nat.le_of_lt_succ b.isLt)
          (by simpa [walkOf, hη_ofFn] using hab)
      · exact hsp.2.2.2.2.2 b.val a.val hgt (Nat.le_of_lt_succ a.isLt)
          (by simpa [walkOf, hη_ofFn] using hab.symm)
    let loops : Fin (m.val + 1) → LoopItem := fun j =>
      have hj : j.val < d.2.length := by rw [hsp.2.1]; exact j.isLt
      let gL := d.2[j.val]'hj
      have hgL_mem : gL ∈ d.2 := List.getElem_mem hj
      have hgL_len : gL.length < N + 1 := by
        have hle_sum : gL.length ≤ (d.2.map List.length).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hgL_mem)
        have h1 : d.1.length + (d.2.map List.length).sum = uL.length := hsp.2.2.1
        have h2 : uL.length = x.1.val := List.length_ofFn
        omega
      let g : Fin gL.length → Step k := fun i => gL.get i
      have hg_ofFn : List.ofFn g = gL := List.ofFn_get gL
      have hg_mem : g ∈ nrClosedFinset gL.length k := by
        have hx_nr : isNonRev uL = true := (Finset.mem_filter.mp x.2.2).2
        have hloop := hsp.2.2.2.1 gL hgL_mem
        simp only [nrClosedFinset, nrFinset, Finset.mem_filter, Finset.mem_univ, true_and, hg_ofFn]
        exact ⟨hloop.2 hx_nr, hloop.1⟩
      ⟨⟨gL.length, hgL_len⟩, ⟨g, hg_mem⟩⟩
    ⟨m, ⟨η, hη_saw⟩, loops⟩
  have htoDst_inj : Function.Injective toDst := by
    intro x₁ x₂ heq
    have hrec_eq : List.ofFn x₁.2.1 = List.ofFn x₂.2.1 := by
      have hsp1 := (decomp_spec (List.ofFn x₁.2.1)).1
      have hsp2 := (decomp_spec (List.ofFn x₂.2.1)).1
      rw [← hsp1, ← hsp2]
      have hη_eq : (decomp (List.ofFn x₁.2.1)).1 = (decomp (List.ofFn x₂.2.1)).1 := by
        have hlist : List.ofFn (toDst x₁).2.1.1 = List.ofFn (toDst x₂).2.1.1 :=
          congrArg (fun y : Dst => List.ofFn y.2.1.1) heq
        have hl1 : List.ofFn (toDst x₁).2.1.1 = (decomp (List.ofFn x₁.2.1)).1 :=
          List.ofFn_get _
        have hl2 : List.ofFn (toDst x₂).2.1.1 = (decomp (List.ofFn x₂.2.1)).1 :=
          List.ofFn_get _
        rwa [hl1, hl2] at hlist
      have hloops_eq : (decomp (List.ofFn x₁.2.1)).2 = (decomp (List.ofFn x₂.2.1)).2 := by
        have hlen1 := (decomp_spec (List.ofFn x₁.2.1)).2.1
        have hlen2 := (decomp_spec (List.ofFn x₂.2.1)).2.1
        have hlist : (List.ofFn (fun i => List.ofFn ((toDst x₁).2.2 i).2.1)) =
            (List.ofFn (fun i => List.ofFn ((toDst x₂).2.2 i).2.1)) :=
          congrArg (fun y : Dst => List.ofFn (fun i => List.ofFn (y.2.2 i).2.1)) heq
        have hl1 : List.ofFn (fun i => List.ofFn ((toDst x₁).2.2 i).2.1) =
            (decomp (List.ofFn x₁.2.1)).2 := by
          apply List.ext_getElem
          · simp only [List.length_ofFn, toDst, hlen1]
          · intro t ht1 ht2
            simp only [List.getElem_ofFn, toDst]
            exact List.ofFn_get _
        have hl2 : List.ofFn (fun i => List.ofFn ((toDst x₂).2.2 i).2.1) =
            (decomp (List.ofFn x₂.2.1)).2 := by
          apply List.ext_getElem
          · simp only [List.length_ofFn, toDst, hlen2]
          · intro t ht1 ht2
            simp only [List.getElem_ofFn, toDst]
            exact List.ofFn_get _
        rwa [hl1, hl2] at hlist
      rw [hη_eq, hloops_eq]
    have hn_eq : x₁.1 = x₂.1 := by
      apply Fin.ext
      have := congrArg List.length hrec_eq
      simpa using this
    rcases x₁ with ⟨n₁, ⟨u₁, hu₁⟩⟩
    rcases x₂ with ⟨n₂, ⟨u₂, hu₂⟩⟩
    dsimp only at hn_eq hrec_eq
    subst hn_eq
    have hu_eq : u₁ = u₂ := List.ofFn_injective hrec_eq
    subst hu_eq
    rfl
  let wtDst (y : Dst) : ℝ :=
    z ^ y.1.val * ∏ j : Fin (y.1.val + 1), z ^ (y.2.2 j).1.val
  have hwt_eq : ∀ x : Src, z ^ x.1.val = wtDst (toDst x) := by
    intro x
    simp only [wtDst, toDst]
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 1
    have hsp := decomp_spec (List.ofFn x.2.1)
    have hsum_loops : ∑ j : Fin ((decomp (List.ofFn x.2.1)).1.length + 1),
        ((decomp (List.ofFn x.2.1)).2[j.val]'(by rw [hsp.2.1]; exact j.isLt)).length =
        ((decomp (List.ofFn x.2.1)).2.map List.length).sum := by
      have hlist : List.ofFn (fun j : Fin ((decomp (List.ofFn x.2.1)).1.length + 1) =>
          ((decomp (List.ofFn x.2.1)).2[j.val]'(by rw [hsp.2.1]; exact j.isLt)).length) =
          (decomp (List.ofFn x.2.1)).2.map List.length := by
        apply List.ext_getElem
        · simp only [List.length_ofFn, List.length_map, hsp.2.1]
        · intro t ht1 ht2
          simp only [List.getElem_ofFn, List.getElem_map]
      calc ∑ j : Fin ((decomp (List.ofFn x.2.1)).1.length + 1),
            ((decomp (List.ofFn x.2.1)).2[j.val]'(by rw [hsp.2.1]; exact j.isLt)).length
          = (List.ofFn (fun j : Fin ((decomp (List.ofFn x.2.1)).1.length + 1) =>
              ((decomp (List.ofFn x.2.1)).2[j.val]'(by rw [hsp.2.1]; exact j.isLt)).length)).sum :=
            (List.sum_ofFn).symm
        _ = ((decomp (List.ofFn x.2.1)).2.map List.length).sum := congrArg List.sum hlist
    have hlen : (List.ofFn x.2.1).length = x.1.val := List.length_ofFn
    have h1 := hsp.2.2.1
    omega
  have hlhs : ∑ x : Src, z ^ x.1.val =
      ∑ n ∈ Finset.range (N + 1), ((nrFinset n k).card : ℝ) * z ^ n := by
    rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range (fun n => ∑ _u : {u : Fin n → Step k // u ∈ nrFinset n k}, z ^ n)]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hloop_sum : ∑ g : LoopItem, z ^ g.1.val = L := by
    rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range (fun ℓ => ∑ _g : {g : Fin ℓ → Step k // g ∈ nrClosedFinset ℓ k}, z ^ ℓ)]
    apply Finset.sum_congr rfl
    intro ℓ _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hrhs : ∑ y : Dst, wtDst y =
      L * ∑ m ∈ Finset.range (N + 1), (f m k : ℝ) * (z * L) ^ m := by
    rw [Fintype.sum_sigma, Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun m => ∑ p : {η : Fin m → Step k // η ∈ sawFinset m k} × (Fin (m + 1) → LoopItem),
        z ^ m * ∏ j : Fin (m + 1), z ^ (p.2 j).1.val)]
    apply Finset.sum_congr rfl
    intro m _
    rw [Fintype.sum_prod_type]
    have hprodL : ∑ f : Fin (m + 1) → LoopItem, ∏ j : Fin (m + 1), z ^ (f j).1.val = L ^ (m + 1) := by
      rw [← Fintype.prod_sum (fun (_ : Fin (m + 1)) (g : LoopItem) => z ^ g.1.val)]
      simp [hloop_sum]
    simp_rw [← Finset.mul_sum, hprodL]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_sawFinset_eq_f, nsmul_eq_mul]
    rw [mul_pow]
    ring
  rw [← hlhs, ← hrhs]
  calc ∑ x : Src, z ^ x.1.val
      = ∑ x : Src, wtDst (toDst x) := Finset.sum_congr rfl (fun x _ => hwt_eq x)
    _ = ∑ y ∈ Finset.univ.image toDst, wtDst y :=
        (Finset.sum_image (fun a _ b _ h => htoDst_inj h)).symm
    _ ≤ ∑ y : Dst, wtDst y := by
        apply Finset.sum_le_univ_sum_of_nonneg
        intro y
        exact mul_nonneg (pow_nonneg hz _) (Finset.prod_nonneg (fun _ _ => pow_nonneg hz _))

/-! ## Section 4: Free-group backtracking trees and reduction to SRW Green function -/

private def pushRed {k : ℕ} (stk : List (Step k)) (s : Step k) : List (Step k) :=
  match stk with
  | t :: ts => if s = opp t then ts else s :: t :: ts
  | [] => [s]

private def runRed {k : ℕ} (stk : List (Step k)) (w : List (Step k)) : List (Step k) :=
  w.foldl pushRed stk

private lemma runRed_nil {k : ℕ} (stk : List (Step k)) : runRed stk [] = stk := rfl

private lemma runRed_cons {k : ℕ} (stk : List (Step k)) (s : Step k) (w : List (Step k)) :
    runRed stk (s :: w) = runRed (pushRed stk s) w := rfl

private lemma runRed_append {k : ℕ} (stk : List (Step k)) (w₁ w₂ : List (Step k)) :
    runRed stk (w₁ ++ w₂) = runRed (runRed stk w₁) w₂ :=
  List.foldl_append

-- TreeWalk forbid n: balanced walks of length n that never step `f` from depth 0 when `forbid = some f`
private def treeWalks {k : ℕ} (forbid : Option (Step k)) : ℕ → Finset (List (Step k))
  | 0 => {[]}
  | 1 => ∅
  | n + 2 =>
    (Finset.univ.filter (fun s : Step k => forbid ≠ some s)).biUnion fun s =>
      (Finset.univ : Finset (Fin (n + 1))).biUnion fun i =>
        (treeWalks (some (opp s)) i.val).biUnion fun w₁ =>
          (treeWalks forbid (n - i.val)).image fun w₂ =>
            s :: (w₁ ++ opp s :: w₂)
termination_by n => n

private lemma treeWalks_zero {k : ℕ} (forbid : Option (Step k)) :
    treeWalks forbid 0 = {[]} := by
  rw [treeWalks]

private lemma treeWalks_one {k : ℕ} (forbid : Option (Step k)) :
    treeWalks forbid 1 = ∅ := by
  rw [treeWalks]

private lemma treeWalks_add_two {k : ℕ} (forbid : Option (Step k)) (n : ℕ) :
    treeWalks forbid (n + 2) =
      (Finset.univ.filter (fun s : Step k => forbid ≠ some s)).biUnion fun s =>
        (Finset.range (n + 1)).biUnion fun i =>
          (treeWalks (some (opp s)) i).biUnion fun w₁ =>
            (treeWalks forbid (n - i)).image fun w₂ =>
              s :: (w₁ ++ opp s :: w₂) := by
  conv_lhs => rw [treeWalks]
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, ⟨i, hi⟩, w₁, hw₁, w₂, hw₂, rfl⟩
    exact ⟨s, hs, i, hi, w₁, hw₁, w₂, hw₂, rfl⟩
  · rintro ⟨s, hs, i, hi, w₁, hw₁, w₂, hw₂, rfl⟩
    exact ⟨s, hs, ⟨i, hi⟩, w₁, hw₁, w₂, hw₂, rfl⟩

private lemma treeWalks_spec {k : ℕ} :
    ∀ (n : ℕ) (forbid : Option (Step k)) (w : List (Step k)),
      w ∈ treeWalks forbid n →
        w.length = n ∧ posList w = 0 ∧
        ∀ (stk : List (Step k)),
          (∀ t ts, stk = t :: ts → forbid = some (opp t)) →
          runRed stk w = stk ∧
          ∀ p : ℕ, p ≤ w.length → ∃ extra : List (Step k), runRed stk (w.take p) = extra ++ stk := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro forbid w hw
    match n with
    | 0 =>
      simp only [treeWalks_zero, Finset.mem_singleton] at hw
      subst hw
      refine ⟨rfl, posList_nil, fun stk _ => ⟨rfl, fun p hp => ⟨[], by simp [runRed_nil]⟩⟩⟩
    | 1 =>
      simp [treeWalks_one] at hw
    | n + 2 =>
      simp only [treeWalks_add_two, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, Finset.mem_image] at hw
      obtain ⟨s, hs, i, hi, w₁, hw₁, w₂, hw₂, rfl⟩ := hw
      have h1 := ih i (by omega) (some (opp s)) w₁ hw₁
      have h2 := ih (n - i) (by omega) forbid w₂ hw₂
      refine ⟨?_, ?_, ?_⟩
      · simp [h1.1, h2.1]; omega
      · funext j
        rw [posList_cons, posList_append, posList_cons, stepVec_opp,
          congrFun h1.2.1 j, congrFun h2.2.1 j]
        simp
      · intro stk hstk
        have hpush : pushRed stk s = s :: stk := by
          cases stk with
          | nil => rfl
          | cons t ts =>
            have hft : forbid = some (opp t) := hstk t ts rfl
            have hne : s ≠ opp t := fun h => hs (by rw [hft, h])
            simp [pushRed, hne]
        have h1s := h1.2.2 (s :: stk) (fun t ts heq => by
          have : t = s := List.cons.inj heq |>.1.symm
          subst this; rfl)
        have h2s := h2.2.2 stk hstk
        constructor
        · rw [runRed_cons, hpush, runRed_append, h1s.1, runRed_cons]
          simp only [pushRed, ↓reduceIte]
          exact h2s.1
        · intro p hp
          cases p with
          | zero => exact ⟨[], by simp [runRed_nil]⟩
          | succ p' =>
            by_cases hp1 : p' ≤ w₁.length
            · have htake : (s :: (w₁ ++ opp s :: w₂)).take (p' + 1) = s :: w₁.take p' := by
                rw [List.take_succ_cons, List.take_append_of_le_length hp1]
              rw [htake, runRed_cons, hpush]
              obtain ⟨extra, hex⟩ := h1s.2 p' hp1
              exact ⟨extra ++ [s], by rw [hex, List.append_assoc]; rfl⟩
            · have hp2 : p' - w₁.length - 1 ≤ w₂.length := by
                simp [h1.1, h2.1] at hp; omega
              have htake : (s :: (w₁ ++ opp s :: w₂)).take (p' + 1) =
                  s :: (w₁ ++ opp s :: w₂.take (p' - w₁.length - 1)) := by
                rw [List.take_succ_cons, List.take_append, List.take_of_length_le (by omega)]
                congr 2
                have : p' - w₁.length = (p' - w₁.length - 1) + 1 := by omega
                conv_lhs => rw [this, List.take_succ_cons]
              rw [htake, runRed_cons, hpush, runRed_append, h1s.1, runRed_cons]
              simp only [pushRed, ↓reduceIte]
              exact h2s.2 (p' - w₁.length - 1) hp2

private lemma treeWalks_parse_unique {k : ℕ} {forbid : Option (Step k)}
    {s₁ s₂ : Step k} {i₁ i₂ j₁ j₂ : ℕ} {w₁ w₁' w₂ w₂' : List (Step k)}
    (hw₁ : w₁ ∈ treeWalks (some (opp s₁)) i₁) (_hw₂ : w₂ ∈ treeWalks forbid j₁)
    (hw₁' : w₁' ∈ treeWalks (some (opp s₂)) i₂) (_hw₂' : w₂' ∈ treeWalks forbid j₂)
    (heq : s₁ :: (w₁ ++ opp s₁ :: w₂) = s₂ :: (w₁' ++ opp s₂ :: w₂')) :
    s₁ = s₂ ∧ w₁ = w₁' ∧ w₂ = w₂' ∧ i₁ = i₂ := by
  have hs : s₁ = s₂ := (List.cons.inj heq).1
  subst hs
  have htail : w₁ ++ opp s₁ :: w₂ = w₁' ++ opp s₁ :: w₂' := (List.cons.inj heq).2
  have h1 := treeWalks_spec i₁ (some (opp s₁)) w₁ hw₁
  have h1' := treeWalks_spec i₂ (some (opp s₁)) w₁' hw₁'
  -- At p = w₁.length + 1, runRed [s₁] returns [] for the first time!
  have hfirst : ∀ (a b : List (Step k)) (ia : ℕ),
      a ∈ treeWalks (some (opp s₁)) ia →
      runRed [s₁] ((a ++ opp s₁ :: b).take (a.length + 1)) = [] ∧
      ∀ p : ℕ, p ≤ a.length → runRed [s₁] ((a ++ opp s₁ :: b).take p) ≠ [] := by
    intro a b ia ha
    have hsp := (treeWalks_spec ia (some (opp s₁)) a ha).2.2 [s₁]
      (fun t ts h => by have := (List.cons.inj h).1; subst this; rfl)
    constructor
    · have ht : (a ++ opp s₁ :: b).take (a.length + 1) = a ++ [opp s₁] := by
        rw [List.take_append, List.take_of_length_le (Nat.le_succ a.length)]
        simp
      rw [ht, runRed_append, hsp.1]
      simp [runRed, pushRed]
    · intro p hp
      rw [List.take_append_of_le_length hp]
      obtain ⟨extra, hex⟩ := hsp.2 p hp
      rw [hex]
      simp
  have hf1 := hfirst w₁ w₂ i₁ hw₁
  have hf2 := hfirst w₁' w₂' i₂ hw₁'
  have hlen : w₁.length = w₁'.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := hf1.1
      rw [htail] at h0
      exact hf2.2 (w₁.length + 1) (by omega) h0
    · have h0 := hf2.1
      rw [← htail] at h0
      exact hf1.2 (w₁'.length + 1) (by omega) h0
  have hw1_eq : w₁ = w₁' := by
    have := congrArg (List.take w₁.length) htail
    rw [List.take_append_of_le_length (le_refl _), List.take_length,
      hlen, List.take_append_of_le_length (le_refl _), List.take_length] at this
    exact this
  subst hw1_eq
  have hw2_eq : w₂ = w₂' := by
    have := List.append_cancel_left htail
    exact (List.cons.inj this).2
  exact ⟨rfl, rfl, hw2_eq, by rw [← h1.1, ← h1'.1]⟩

private lemma card_treeWalks_some_eq {k : ℕ} :
    ∀ n : ℕ, ∀ s₁ s₂ : Step k,
      (treeWalks (some s₁) n).card = (treeWalks (some s₂) n).card ∧
      (∀ (forbid : Option (Step k)),
        (treeWalks forbid (n + 2)).card =
          (Finset.univ.filter (fun s : Step k => forbid ≠ some s)).card *
            ∑ i ∈ Finset.range (n + 1),
              (treeWalks (some s₁) i).card * (treeWalks forbid (n - i)).card) := by
  -- Prove independently: first card formula for treeWalks forbid (n + 2), then independence of s
  -- Actually prove both simultaneously by strong induction on n!
  have hcard_form : ∀ (n : ℕ) (forbid : Option (Step k)),
      (treeWalks forbid (n + 2)).card =
        ∑ s ∈ Finset.univ.filter (fun s : Step k => forbid ≠ some s),
          ∑ i ∈ Finset.range (n + 1),
            (treeWalks (some (opp s)) i).card * (treeWalks forbid (n - i)).card := by
    intro n forbid
    rw [treeWalks_add_two]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro s _
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro i _
        rw [Finset.card_biUnion]
        · have h1 : ∀ w₁ ∈ treeWalks (some (opp s)) i,
              ((treeWalks forbid (n - i)).image (fun w₂ => s :: (w₁ ++ opp s :: w₂))).card =
                (treeWalks forbid (n - i)).card := by
            intro w₁ _
            apply Finset.card_image_of_injective
            intro a b h
            have h1 := List.append_cancel_left (List.cons.inj h).2
            exact (List.cons.inj h1).2
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
        · intro w₁ hw₁ w₁' hw₁' hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro w hwA hwB
          obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hwA
          obtain ⟨w₂', hw₂', heq⟩ := Finset.mem_image.mp hwB
          exact hne (treeWalks_parse_unique hw₁ hw₂ hw₁' hw₂' heq.symm).2.1
      · intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hwA hwB
        obtain ⟨w₁, hw₁, hwA'⟩ := Finset.mem_biUnion.mp hwA
        obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hwA'
        obtain ⟨w₁', hw₁', hwB'⟩ := Finset.mem_biUnion.mp hwB
        obtain ⟨w₂', hw₂', heq⟩ := Finset.mem_image.mp hwB'
        exact hne (treeWalks_parse_unique hw₁ hw₂ hw₁' hw₂' heq.symm).2.2.2
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwA hwB
      obtain ⟨i₁, _, hwA1⟩ := Finset.mem_biUnion.mp hwA
      obtain ⟨w₁, hw₁, hwA2⟩ := Finset.mem_biUnion.mp hwA1
      obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hwA2
      obtain ⟨i₂, _, hwB1⟩ := Finset.mem_biUnion.mp hwB
      obtain ⟨w₁', hw₁', hwB2⟩ := Finset.mem_biUnion.mp hwB1
      obtain ⟨w₂', hw₂', heq⟩ := Finset.mem_image.mp hwB2
      exact hne (treeWalks_parse_unique hw₁ hw₂ hw₁' hw₂' heq.symm).1
  have hind : ∀ n : ℕ, ∀ s₁ s₂ : Step k,
      (treeWalks (some s₁) n).card = (treeWalks (some s₂) n).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s₁ s₂
      match n with
      | 0 => simp [treeWalks_zero]
      | 1 => simp [treeWalks_one]
      | n + 2 =>
        rw [hcard_form, hcard_form]
        have h1 : ∀ s : Step k, (Finset.univ.filter (fun t : Step k => some s ≠ some t)).card =
            2 * k - 1 := by
          intro s
          have : Finset.univ.filter (fun t : Step k => some s ≠ some t) = Finset.univ.erase s := by
            ext t; simp [eq_comm]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_step]
        have hsum1 : ∀ t ∈ Finset.univ.filter (fun t : Step k => some s₁ ≠ some t),
            ∑ i ∈ Finset.range (n + 1),
              (treeWalks (some (opp t)) i).card * (treeWalks (some s₁) (n - i)).card =
            ∑ i ∈ Finset.range (n + 1),
              (treeWalks (some s₁) i).card * (treeWalks (some s₁) (n - i)).card := by
          intro t _
          apply Finset.sum_congr rfl
          intro i hi
          rw [ih i (by simp at hi; omega) (opp t) s₁]
        have hsum2 : ∀ t ∈ Finset.univ.filter (fun t : Step k => some s₂ ≠ some t),
            ∑ i ∈ Finset.range (n + 1),
              (treeWalks (some (opp t)) i).card * (treeWalks (some s₂) (n - i)).card =
            ∑ i ∈ Finset.range (n + 1),
              (treeWalks (some s₁) i).card * (treeWalks (some s₁) (n - i)).card := by
          intro t _
          apply Finset.sum_congr rfl
          intro i hi
          rw [ih i (by simp at hi; omega) (opp t) s₁,
              ih (n - i) (by omega) s₂ s₁]
        rw [Finset.sum_congr rfl hsum1, Finset.sum_congr rfl hsum2,
          Finset.sum_const, Finset.sum_const, h1 s₁, h1 s₂]
  intro n s₁ s₂
  refine ⟨hind n s₁ s₂, fun forbid => ?_⟩
  rw [hcard_form]
  have hconst : ∀ s ∈ Finset.univ.filter (fun s : Step k => forbid ≠ some s),
      ∑ i ∈ Finset.range (n + 1),
        (treeWalks (some (opp s)) i).card * (treeWalks forbid (n - i)).card =
      ∑ i ∈ Finset.range (n + 1),
        (treeWalks (some s₁) i).card * (treeWalks forbid (n - i)).card := by
    intro s _
    apply Finset.sum_congr rfl
    intro i _
    rw [hind i (opp s) s₁]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

private lemma card_treeWalks_odd {k : ℕ} :
    ∀ m : ℕ, ∀ forbid : Option (Step k), (treeWalks forbid (2 * m + 1)).card = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro forbid
    cases m with
    | zero => simp [treeWalks_one]
    | succ m =>
      by_cases hk0 : k = 0
      · subst hk0
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, treeWalks_add_two]
        simp [Step]
      · let s₀ : Step k := (⟨0, by omega⟩, true)
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega]
        rw [(card_treeWalks_some_eq (2 * m + 1) s₀ s₀).2 forbid]
        have hzero : ∑ i ∈ Finset.range (2 * m + 1 + 1),
            (treeWalks (some s₀) i).card * (treeWalks forbid (2 * m + 1 - i)).card = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · have hodd : 2 * m + 1 - (j + j) = 2 * (m - j) + 1 := by simp at hi; omega
            rw [hodd, ih (m - j) (by omega) forbid, mul_zero]
          · rw [ih j (by simp at hi; omega) (some s₀), zero_mul]
        rw [hzero, mul_zero]

private lemma treeWalks_B_tendsto {k : ℕ} (hk : 2 ≤ k) :
    let s₀ : Step k := (⟨0, by omega⟩, true)
    let x : ℝ := 1 / (2 * (k : ℝ))
    let B : ℕ → ℝ := fun K => ∑ i ∈ Finset.range (K + 1), ((treeWalks (some s₀) i).card : ℝ) * x ^ i
    Tendsto B atTop (𝓝 (2 * (k : ℝ) / (2 * (k : ℝ) - 1))) := by
  intro s₀ x B
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hxpos : 0 < x := by positivity
  have h2k1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hrec : ∀ n : ℕ, ((treeWalks (some s₀) (n + 2)).card : ℝ) =
      (2 * (k : ℝ) - 1) * ∑ i ∈ Finset.range (n + 1),
        ((treeWalks (some s₀) i).card : ℝ) * ((treeWalks (some s₀) (n - i)).card : ℝ) := by
    intro n
    have h1 := (card_treeWalks_some_eq n s₀ s₀).2 (some s₀)
    have hcard : (Finset.univ.filter (fun s : Step k => some s₀ ≠ some s)).card = 2 * k - 1 := by
      have : Finset.univ.filter (fun s : Step k => some s₀ ≠ some s) = Finset.univ.erase s₀ := by
        ext t; simp [eq_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_step]
    rw [hcard] at h1
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h1R : ((treeWalks (some s₀) (n + 2)).card : ℝ) =
        (((2 * k - 1) * ∑ i ∈ Finset.range (n + 1),
          (treeWalks (some s₀) i).card * (treeWalks (some s₀) (n - i)).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    simpa [hcast] using h1R
  -- Upper bound B K ≤ 2k / (2k - 1) by induction
  have hB_le : ∀ K : ℕ, B K ≤ 2 * (k : ℝ) / (2 * (k : ℝ) - 1) := by
    intro K
    induction K using Nat.strong_induction_on with
    | h K ih =>
      match K with
      | 0 =>
        simp only [B, Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one, treeWalks_zero,
          Finset.card_singleton, Nat.cast_one]
        rw [le_div_iff₀ h2k1]; linarith
      | 1 =>
        simp only [B, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          mul_one, treeWalks_zero, treeWalks_one, Finset.card_singleton, Finset.card_empty,
          Nat.cast_one, Nat.cast_zero, zero_mul, add_zero]
        rw [le_div_iff₀ h2k1]; linarith
      | K + 2 =>
        have hsplit : B (K + 2) = 1 +
            ∑ n ∈ Finset.range (K + 1), ((treeWalks (some s₀) (n + 2)).card : ℝ) * x ^ (n + 2) := by
          have h0 : B (K + 2) = ∑ i ∈ Finset.range (K + 3),
              ((treeWalks (some s₀) i).card : ℝ) * x ^ i := rfl
          rw [h0, Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [Nat.zero_add, Nat.add_assoc, treeWalks_zero, treeWalks_one,
            Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero,
            pow_zero, mul_one, zero_mul, add_zero]
          rw [add_comm]
        rw [hsplit]
        have hsum_le : ∑ n ∈ Finset.range (K + 1),
            ((treeWalks (some s₀) (n + 2)).card : ℝ) * x ^ (n + 2) ≤
            (2 * (k : ℝ) - 1) * x ^ 2 * (B K) ^ 2 := by
          have hterm : ∀ n ∈ Finset.range (K + 1),
              ((treeWalks (some s₀) (n + 2)).card : ℝ) * x ^ (n + 2) =
              (2 * (k : ℝ) - 1) * x ^ 2 *
                ∑ i ∈ Finset.range (n + 1),
                  (((treeWalks (some s₀) i).card : ℝ) * x ^ i) *
                  (((treeWalks (some s₀) (n - i)).card : ℝ) * x ^ (n - i)) := by
            intro n _
            rw [hrec n, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hpow : x ^ (n + 2) = x ^ 2 * x ^ i * x ^ (n - i) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            rw [hpow]; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          -- Sum over i + j ≤ K is ≤ (∑_{i ≤ K} ...)(∑_{j ≤ K} ...)
          rw [sq, Finset.sum_mul_sum]
          let f := fun i : ℕ => ((treeWalks (some s₀) i).card : ℝ) * x ^ i
          have hmaps : ∀ p ∈ (Finset.range (K + 1)).sigma (fun n => Finset.range (n + 1)),
              (p.2, p.1 - p.2) ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1) := by
            intro ⟨n, i⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            simp only [Finset.mem_product, Finset.mem_range]
            omega
          have hinj : Set.InjOn (fun p : (n : ℕ) × ℕ => (p.2, p.1 - p.2))
              ((Finset.range (K + 1)).sigma (fun n => Finset.range (n + 1))) := by
            rintro ⟨n₁, i₁⟩ hp1 ⟨n₂, i₂⟩ hp2 heq
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp1 hp2
            have h1 : i₁ = i₂ := congrArg Prod.fst heq
            have h2 : n₁ - i₁ = n₂ - i₂ := congrArg Prod.snd heq
            have hn : n₁ = n₂ := by omega
            subst hn h1; rfl
          calc ∑ n ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (n + 1), f i * f (n - i)
              = ∑ p ∈ (Finset.range (K + 1)).sigma (fun n => Finset.range (n + 1)),
                  f p.2 * f (p.1 - p.2) :=
                (Finset.sum_sigma (Finset.range (K + 1)) (fun n => Finset.range (n + 1))
                  (fun p => f p.2 * f (p.1 - p.2))).symm
            _ = ∑ q ∈ ((Finset.range (K + 1)).sigma (fun n => Finset.range (n + 1))).image
                  (fun p => (p.2, p.1 - p.2)), f q.1 * f q.2 :=
                (Finset.sum_image (f := fun q : ℕ × ℕ => f q.1 * f q.2) hinj).symm
            _ ≤ ∑ q ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), f q.1 * f q.2 := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro q hq
                  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
                  exact hmaps p hp
                · intro q _ _
                  exact mul_nonneg (by positivity) (by positivity)
            _ = ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), f i * f j :=
                Finset.sum_product _ _ _
        have hBK : B K ≤ 2 * (k : ℝ) / (2 * (k : ℝ) - 1) := ih K (by omega)
        have hBK0 : 0 ≤ B K := Finset.sum_nonneg (fun _ _ => by positivity)
        have hsq : (B K) ^ 2 ≤ (2 * (k : ℝ) / (2 * (k : ℝ) - 1)) ^ 2 :=
          pow_le_pow_left₀ hBK0 hBK 2
        have halg : 1 + (2 * (k : ℝ) - 1) * x ^ 2 * (2 * (k : ℝ) / (2 * (k : ℝ) - 1)) ^ 2 =
            2 * (k : ℝ) / (2 * (k : ℝ) - 1) := by
          simp only [x]; field_simp; ring
        calc 1 + ∑ n ∈ Finset.range (K + 1), ((treeWalks (some s₀) (n + 2)).card : ℝ) * x ^ (n + 2)
            ≤ 1 + (2 * (k : ℝ) - 1) * x ^ 2 * (B K) ^ 2 := by linarith
          _ ≤ 1 + (2 * (k : ℝ) - 1) * x ^ 2 * (2 * (k : ℝ) / (2 * (k : ℝ) - 1)) ^ 2 := by
              linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ (2 * (k : ℝ) - 1) * x ^ 2 by positivity)]
          _ = 2 * (k : ℝ) / (2 * (k : ℝ) - 1) := halg
  have hB_mono : Monotone B := by
    apply monotone_nat_of_le_succ
    intro K
    simp only [B, Finset.sum_range_succ]
    linarith [show (0 : ℝ) ≤ ((treeWalks (some s₀) (K + 1)).card : ℝ) * x ^ (K + 1) by positivity]
  have hB_bdd : BddAbove (Set.range B) := ⟨2 * (k : ℝ) / (2 * (k : ℝ) - 1), by rintro _ ⟨K, rfl⟩; exact hB_le K⟩
  set L := ⨆ K, B K
  have hlim : Tendsto B atTop (𝓝 L) := tendsto_atTop_ciSup hB_mono hB_bdd
  have hL_le : L ≤ 2 * (k : ℝ) / (2 * (k : ℝ) - 1) := ciSup_le hB_le
  -- Lower inequality: 1 + (2k - 1) x^2 B(K)^2 ≤ B(2K + 2)
  have hB_ge : ∀ K : ℕ, 1 + (2 * (k : ℝ) - 1) * x ^ 2 * (B K) ^ 2 ≤ B (2 * K + 2) := by
    intro K
    have hsplit : B (2 * K + 2) = 1 +
        ∑ n ∈ Finset.range (2 * K + 1), ((treeWalks (some s₀) (n + 2)).card : ℝ) * x ^ (n + 2) := by
      have h0 : B (2 * K + 2) = ∑ i ∈ Finset.range (2 * K + 3),
          ((treeWalks (some s₀) i).card : ℝ) * x ^ i := rfl
      rw [h0, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.zero_add, Nat.add_assoc, treeWalks_zero, treeWalks_one,
        Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero,
        pow_zero, mul_one, zero_mul, add_zero]
      rw [add_comm]
    rw [hsplit]
    apply add_le_add (le_refl 1)
    let f := fun i : ℕ => ((treeWalks (some s₀) i).card : ℝ) * x ^ i
    have hterm : ∀ n ∈ Finset.range (2 * K + 1),
        ((treeWalks (some s₀) (n + 2)).card : ℝ) * x ^ (n + 2) =
        (2 * (k : ℝ) - 1) * x ^ 2 * ∑ i ∈ Finset.range (n + 1), f i * f (n - i) := by
      intro n _
      rw [hrec n, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : x ^ (n + 2) = x ^ 2 * x ^ i * x ^ (n - i) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      simp only [f]; rw [hpow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hmaps : ∀ q ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
        (⟨q.1 + q.2, q.1⟩ : (n : ℕ) × ℕ) ∈
          (Finset.range (2 * K + 1)).sigma (fun n => Finset.range (n + 1)) := by
      intro ⟨i, j⟩ hq
      simp only [Finset.mem_product, Finset.mem_range] at hq
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    have hinj : Set.InjOn (fun q : ℕ × ℕ => (⟨q.1 + q.2, q.1⟩ : (n : ℕ) × ℕ))
        ((Finset.range (K + 1) ×ˢ Finset.range (K + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      have h1 : i₁ = i₂ := by simpa using congrArg Sigma.snd heq
      have h2 : i₁ + j₁ = i₂ + j₂ := congrArg Sigma.fst heq
      ext <;> omega
    calc ∑ q ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), f q.1 * f q.2
        = ∑ q ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
            f (⟨q.1 + q.2, q.1⟩ : (n : ℕ) × ℕ).2 * f ((⟨q.1 + q.2, q.1⟩ : (n : ℕ) × ℕ).1 - (⟨q.1 + q.2, q.1⟩ : (n : ℕ) × ℕ).2) := by
          apply Finset.sum_congr rfl; intro ⟨i, j⟩ _; simp
      _ = ∑ p ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).image (fun q => (⟨q.1 + q.2, q.1⟩ : (n : ℕ) × ℕ)),
            f p.2 * f (p.1 - p.2) :=
          (Finset.sum_image (f := fun p : (n : ℕ) × ℕ => f p.2 * f (p.1 - p.2)) hinj).symm
      _ ≤ ∑ p ∈ (Finset.range (2 * K + 1)).sigma (fun n => Finset.range (n + 1)),
            f p.2 * f (p.1 - p.2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
            exact hmaps q hq
          · intro p _ _; exact mul_nonneg (by positivity) (by positivity)
      _ = ∑ n ∈ Finset.range (2 * K + 1), ∑ i ∈ Finset.range (n + 1), f i * f (n - i) :=
          Finset.sum_sigma _ _ _
  have hlim_sub : Tendsto (fun K => B (2 * K + 2)) atTop (𝓝 L) :=
    hlim.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hlim_lhs : Tendsto (fun K => 1 + (2 * (k : ℝ) - 1) * x ^ 2 * (B K) ^ 2) atTop
      (𝓝 (1 + (2 * (k : ℝ) - 1) * x ^ 2 * L ^ 2)) := by
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul (hlim.pow 2))
  have hL_ge : 1 + (2 * (k : ℝ) - 1) * x ^ 2 * L ^ 2 ≤ L :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_sub (Eventually.of_forall hB_ge)
  have hfact : ((2 * (k : ℝ) - 1) / (2 * (k : ℝ)) * L - 1) * (1 / (2 * (k : ℝ)) * L - 1) =
      (2 * (k : ℝ) - 1) * x ^ 2 * L ^ 2 - L + 1 := by
    simp only [x]; field_simp; ring
  have hprod_le : ((2 * (k : ℝ) - 1) / (2 * (k : ℝ)) * L - 1) * (1 / (2 * (k : ℝ)) * L - 1) ≤ 0 := by
    linarith
  have hfac2 : 1 / (2 * (k : ℝ)) * L - 1 < 0 := by
    have h1 : L ≤ 2 * (k : ℝ) / (2 * (k : ℝ) - 1) := hL_le
    have h2 : 1 / (2 * (k : ℝ)) * (2 * (k : ℝ) / (2 * (k : ℝ) - 1)) = 1 / (2 * (k : ℝ) - 1) := by
      field_simp
    have h3 : 1 / (2 * (k : ℝ) - 1) < 1 := by
      rw [div_lt_one h2k1]; linarith
    have h4 : 1 / (2 * (k : ℝ)) * L ≤ 1 / (2 * (k : ℝ)) * (2 * (k : ℝ) / (2 * (k : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hfac1 : 0 ≤ (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) * L - 1 := by
    by_contra hlt
    push Not at hlt
    have := mul_pos_of_neg_of_neg hlt hfac2
    linarith
  have hL_eq : L = 2 * (k : ℝ) / (2 * (k : ℝ) - 1) := by
    apply le_antisymm hL_le
    rw [div_le_iff₀ h2k1]
    have h1 : 1 ≤ (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) * L := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (k : ℝ) by positivity)
    have h3 : 2 * (k : ℝ) * ((2 * (k : ℝ) - 1) / (2 * (k : ℝ)) * L) = L * (2 * (k : ℝ) - 1) := by
      field_simp
    linarith
  rwa [hL_eq] at hlim

private lemma treeWalks_A_tendsto {k : ℕ} (hk : 2 ≤ k) :
    let x : ℝ := 1 / (2 * (k : ℝ))
    let A : ℕ → ℝ := fun K => ∑ i ∈ Finset.range (K + 1), ((treeWalks (none : Option (Step k)) i).card : ℝ) * x ^ i
    Tendsto A atTop (𝓝 ((2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 2))) := by
  intro x A
  let s₀ : Step k := (⟨0, by omega⟩, true)
  let B : ℕ → ℝ := fun K => ∑ i ∈ Finset.range (K + 1), ((treeWalks (some s₀) i).card : ℝ) * x ^ i
  have hBlim : Tendsto B atTop (𝓝 (2 * (k : ℝ) / (2 * (k : ℝ) - 1))) := treeWalks_B_tendsto hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hxpos : 0 < x := by positivity
  have h2k1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have h2k2 : (0 : ℝ) < 2 * (k : ℝ) - 2 := by linarith
  have hrec : ∀ n : ℕ, ((treeWalks (none : Option (Step k)) (n + 2)).card : ℝ) =
      2 * (k : ℝ) * ∑ i ∈ Finset.range (n + 1),
        ((treeWalks (some s₀) i).card : ℝ) * ((treeWalks (none : Option (Step k)) (n - i)).card : ℝ) := by
    intro n
    have h1 := (card_treeWalks_some_eq n s₀ s₀).2 none
    have hcard : (Finset.univ.filter (fun s : Step k => (none : Option (Step k)) ≠ some s)).card = 2 * k := by
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, Finset.filter_true, Finset.card_univ, card_step]
    rw [hcard] at h1
    exact_mod_cast h1
  have hB_le : ∀ K : ℕ, B K ≤ 2 * (k : ℝ) / (2 * (k : ℝ) - 1) := by
    intro K
    have hmono : Monotone B := by
      apply monotone_nat_of_le_succ
      intro m; simp only [B, Finset.sum_range_succ]
      linarith [show (0 : ℝ) ≤ ((treeWalks (some s₀) (m + 1)).card : ℝ) * x ^ (m + 1) by positivity]
    exact ge_of_tendsto hBlim (Filter.eventually_atTop.mpr ⟨K, fun m hm => hmono hm⟩)
  have hA_le : ∀ K : ℕ, A K ≤ (2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 2) := by
    intro K
    induction K using Nat.strong_induction_on with
    | h K ih =>
      match K with
      | 0 =>
        simp only [A, Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one, treeWalks_zero,
          Finset.card_singleton, Nat.cast_one]
        rw [le_div_iff₀ h2k2]; linarith
      | 1 =>
        simp only [A, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          mul_one, treeWalks_zero, treeWalks_one, Finset.card_singleton, Finset.card_empty,
          Nat.cast_one, Nat.cast_zero, zero_mul, add_zero]
        rw [le_div_iff₀ h2k2]; linarith
      | K + 2 =>
        have hsplit : A (K + 2) = 1 +
            ∑ n ∈ Finset.range (K + 1), ((treeWalks (none : Option (Step k)) (n + 2)).card : ℝ) * x ^ (n + 2) := by
          have h0 : A (K + 2) = ∑ i ∈ Finset.range (K + 3),
              ((treeWalks (none : Option (Step k)) i).card : ℝ) * x ^ i := rfl
          rw [h0, Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [Nat.zero_add, Nat.add_assoc, treeWalks_zero, treeWalks_one,
            Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero,
            pow_zero, mul_one, zero_mul, add_zero]
          rw [add_comm]
        rw [hsplit]
        let f := fun i : ℕ => ((treeWalks (some s₀) i).card : ℝ) * x ^ i
        let g := fun i : ℕ => ((treeWalks (none : Option (Step k)) i).card : ℝ) * x ^ i
        have hsum_le : ∑ n ∈ Finset.range (K + 1),
            ((treeWalks (none : Option (Step k)) (n + 2)).card : ℝ) * x ^ (n + 2) ≤
            2 * (k : ℝ) * x ^ 2 * (B K * A K) := by
          have hterm : ∀ n ∈ Finset.range (K + 1),
              ((treeWalks (none : Option (Step k)) (n + 2)).card : ℝ) * x ^ (n + 2) =
              2 * (k : ℝ) * x ^ 2 * ∑ i ∈ Finset.range (n + 1), f i * g (n - i) := by
            intro n _
            rw [hrec n, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hpow : x ^ (n + 2) = x ^ 2 * x ^ i * x ^ (n - i) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            simp only [f, g]; rw [hpow]; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [Finset.sum_mul_sum]
          have hmaps : ∀ p ∈ (Finset.range (K + 1)).sigma (fun n => Finset.range (n + 1)),
              (p.2, p.1 - p.2) ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1) := by
            intro ⟨n, i⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            simp only [Finset.mem_product, Finset.mem_range]; omega
          have hinj : Set.InjOn (fun p : (n : ℕ) × ℕ => (p.2, p.1 - p.2))
              ((Finset.range (K + 1)).sigma (fun n => Finset.range (n + 1))) := by
            rintro ⟨n₁, i₁⟩ hp1 ⟨n₂, i₂⟩ hp2 heq
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp1 hp2
            have h1 : i₁ = i₂ := congrArg Prod.fst heq
            have h2 : n₁ - i₁ = n₂ - i₂ := congrArg Prod.snd heq
            have hn : n₁ = n₂ := by omega
            subst hn h1; rfl
          calc ∑ n ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (n + 1), f i * g (n - i)
              = ∑ p ∈ (Finset.range (K + 1)).sigma (fun n => Finset.range (n + 1)),
                  f p.2 * g (p.1 - p.2) :=
                (Finset.sum_sigma (Finset.range (K + 1)) (fun n => Finset.range (n + 1))
                  (fun p => f p.2 * g (p.1 - p.2))).symm
            _ = ∑ q ∈ ((Finset.range (K + 1)).sigma (fun n => Finset.range (n + 1))).image
                  (fun p => (p.2, p.1 - p.2)), f q.1 * g q.2 :=
                (Finset.sum_image (f := fun q : ℕ × ℕ => f q.1 * g q.2) hinj).symm
            _ ≤ ∑ q ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), f q.1 * g q.2 := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact hmaps p hp
                · intro q _ _; exact mul_nonneg (by positivity) (by positivity)
            _ = ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), f i * g j :=
                Finset.sum_product _ _ _
        have hAK : A K ≤ (2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 2) := ih K (by omega)
        have hAK0 : 0 ≤ A K := Finset.sum_nonneg (fun _ _ => by positivity)
        have hBK0 : 0 ≤ B K := Finset.sum_nonneg (fun _ _ => by positivity)
        have hmul : B K * A K ≤ (2 * (k : ℝ) / (2 * (k : ℝ) - 1)) * ((2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 2)) :=
          mul_le_mul (hB_le K) hAK hAK0 (by positivity)
        have halg : 1 + 2 * (k : ℝ) * x ^ 2 *
            ((2 * (k : ℝ) / (2 * (k : ℝ) - 1)) * ((2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 2))) =
            (2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 2) := by
          have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
          simp only [x]; field_simp [h2k1.ne', h2k2.ne', hk1]; ring
        calc 1 + ∑ n ∈ Finset.range (K + 1), ((treeWalks (none : Option (Step k)) (n + 2)).card : ℝ) * x ^ (n + 2)
            ≤ 1 + 2 * (k : ℝ) * x ^ 2 * (B K * A K) := by linarith
          _ ≤ 1 + 2 * (k : ℝ) * x ^ 2 *
              ((2 * (k : ℝ) / (2 * (k : ℝ) - 1)) * ((2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 2))) := by
              linarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * (k : ℝ) * x ^ 2 by positivity)]
          _ = (2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 2) := halg
  have hA_mono : Monotone A := by
    apply monotone_nat_of_le_succ
    intro K; simp only [A, Finset.sum_range_succ]
    linarith [show (0 : ℝ) ≤ ((treeWalks (none : Option (Step k)) (K + 1)).card : ℝ) * x ^ (K + 1) by positivity]
  have hA_bdd : BddAbove (Set.range A) := ⟨(2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 2), by rintro _ ⟨K, rfl⟩; exact hA_le K⟩
  set LA := ⨆ K, A K
  have hlim : Tendsto A atTop (𝓝 LA) := tendsto_atTop_ciSup hA_mono hA_bdd
  have hLA_le : LA ≤ (2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 2) := ciSup_le hA_le
  have hA_ge : ∀ K : ℕ, 1 + 2 * (k : ℝ) * x ^ 2 * (B K * A K) ≤ A (2 * K + 2) := by
    intro K
    have hsplit : A (2 * K + 2) = 1 +
        ∑ n ∈ Finset.range (2 * K + 1), ((treeWalks (none : Option (Step k)) (n + 2)).card : ℝ) * x ^ (n + 2) := by
      have h0 : A (2 * K + 2) = ∑ i ∈ Finset.range (2 * K + 3),
          ((treeWalks (none : Option (Step k)) i).card : ℝ) * x ^ i := rfl
      rw [h0, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.zero_add, Nat.add_assoc, treeWalks_zero, treeWalks_one,
        Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero,
        pow_zero, mul_one, zero_mul, add_zero]
      rw [add_comm]
    rw [hsplit]
    apply add_le_add (le_refl 1)
    let f := fun i : ℕ => ((treeWalks (some s₀) i).card : ℝ) * x ^ i
    let g := fun i : ℕ => ((treeWalks (none : Option (Step k)) i).card : ℝ) * x ^ i
    have hterm : ∀ n ∈ Finset.range (2 * K + 1),
        ((treeWalks (none : Option (Step k)) (n + 2)).card : ℝ) * x ^ (n + 2) =
        2 * (k : ℝ) * x ^ 2 * ∑ i ∈ Finset.range (n + 1), f i * g (n - i) := by
      intro n _
      rw [hrec n, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : x ^ (n + 2) = x ^ 2 * x ^ i * x ^ (n - i) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      simp only [f, g]; rw [hpow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hmaps : ∀ q ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
        (⟨q.1 + q.2, q.1⟩ : (n : ℕ) × ℕ) ∈
          (Finset.range (2 * K + 1)).sigma (fun n => Finset.range (n + 1)) := by
      intro ⟨i, j⟩ hq
      simp only [Finset.mem_product, Finset.mem_range] at hq
      simp only [Finset.mem_sigma, Finset.mem_range]; omega
    have hinj : Set.InjOn (fun q : ℕ × ℕ => (⟨q.1 + q.2, q.1⟩ : (n : ℕ) × ℕ))
        ((Finset.range (K + 1) ×ˢ Finset.range (K + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      have h1 : i₁ = i₂ := by simpa using congrArg Sigma.snd heq
      have h2 : i₁ + j₁ = i₂ + j₂ := congrArg Sigma.fst heq
      ext <;> omega
    calc ∑ q ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), f q.1 * g q.2
        = ∑ q ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
            f (⟨q.1 + q.2, q.1⟩ : (n : ℕ) × ℕ).2 * g ((⟨q.1 + q.2, q.1⟩ : (n : ℕ) × ℕ).1 - (⟨q.1 + q.2, q.1⟩ : (n : ℕ) × ℕ).2) := by
          apply Finset.sum_congr rfl; intro ⟨i, j⟩ _; simp
      _ = ∑ p ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).image (fun q => (⟨q.1 + q.2, q.1⟩ : (n : ℕ) × ℕ)),
            f p.2 * g (p.1 - p.2) :=
          (Finset.sum_image (f := fun p : (n : ℕ) × ℕ => f p.2 * g (p.1 - p.2)) hinj).symm
      _ ≤ ∑ p ∈ (Finset.range (2 * K + 1)).sigma (fun n => Finset.range (n + 1)),
            f p.2 * g (p.1 - p.2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp; exact hmaps q hq
          · intro p _ _; exact mul_nonneg (by positivity) (by positivity)
      _ = ∑ n ∈ Finset.range (2 * K + 1), ∑ i ∈ Finset.range (n + 1), f i * g (n - i) :=
          Finset.sum_sigma _ _ _
  have hlim_sub : Tendsto (fun K => A (2 * K + 2)) atTop (𝓝 LA) :=
    hlim.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hlim_lhs : Tendsto (fun K => 1 + 2 * (k : ℝ) * x ^ 2 * (B K * A K)) atTop
      (𝓝 (1 + 2 * (k : ℝ) * x ^ 2 * (2 * (k : ℝ) / (2 * (k : ℝ) - 1) * LA))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (hBlim.mul hlim))
  have hLA_ge : 1 + 2 * (k : ℝ) * x ^ 2 * (2 * (k : ℝ) / (2 * (k : ℝ) - 1) * LA) ≤ LA :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_sub (Eventually.of_forall hA_ge)
  have hcoeff : 2 * (k : ℝ) * x ^ 2 * (2 * (k : ℝ) / (2 * (k : ℝ) - 1)) = 1 / (2 * (k : ℝ) - 1) := by
    simp only [x]; field_simp
  have hLA_eq : LA = (2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 2) := by
    apply le_antisymm hLA_le
    rw [div_le_iff₀ h2k2]
    have h1 : 1 + 1 / (2 * (k : ℝ) - 1) * LA ≤ LA := by
      have : 2 * (k : ℝ) * x ^ 2 * (2 * (k : ℝ) / (2 * (k : ℝ) - 1) * LA) =
          1 / (2 * (k : ℝ) - 1) * LA := by rw [← mul_assoc, hcoeff]
      linarith
    have h2 : (2 * (k : ℝ) - 1) * (1 + 1 / (2 * (k : ℝ) - 1) * LA) ≤ (2 * (k : ℝ) - 1) * LA :=
      mul_le_mul_of_nonneg_left h1 h2k1.le
    have h3 : (2 * (k : ℝ) - 1) * (1 + 1 / (2 * (k : ℝ) - 1) * LA) = 2 * (k : ℝ) - 1 + LA := by
      field_simp
    linarith
  rwa [hLA_eq] at hlim

-- Closed simple random walks (allowing reversals)
private def closedWalks (n k : ℕ) : Finset (Fin n → Step k) :=
  Finset.univ.filter (fun u => posList (List.ofFn u) = 0)

-- Insert backtracking trees into a non-reversing walk: t₀ ++ s₁ :: t₁ ++ ... ++ s_m :: t_m
private def insertTrees {k : ℕ} : List (Step k) → List (Step k) → List (List (Step k)) → List (Step k)
  | [], t0, _ => t0
  | s :: rest, t0, t1 :: ts => t0 ++ s :: insertTrees rest t1 ts
  | s :: _, t0, [] => t0 ++ [s]

private lemma insertTrees_spec {k : ℕ} :
    ∀ (γ : List (Step k)) (t0 : List (Step k)) (ts : List (List (Step k)))
      (stk : List (Step k)),
      isNonRev γ = true →
      (hts : ts.length = γ.length) →
      (∀ t rest, stk = t :: rest → γ.head? ≠ some (opp t)) →
      (∀ t rest, stk = t :: rest → ∃ n, t0 ∈ treeWalks (some (opp t)) n) →
      (stk = [] → ∃ n, t0 ∈ treeWalks none n) →
      (∀ j : Fin γ.length, ∃ n,
        (ts[j.val]'(by rw [hts]; exact j.isLt)) ∈ treeWalks (some (opp (γ[j.val]'j.isLt))) n) →
      runRed stk (insertTrees γ t0 ts) = γ.reverse ++ stk ∧
      posList (insertTrees γ t0 ts) = posList γ ∧
      (insertTrees γ t0 ts).length = γ.length + t0.length + (ts.map List.length).sum ∧
      (∀ p : ℕ, p ≤ (insertTrees γ t0 ts).length →
        ∃ extra : List (Step k), runRed stk ((insertTrees γ t0 ts).take p) = extra ++ stk) ∧
      (∀ p : ℕ, t0.length < p → p ≤ (insertTrees γ t0 ts).length →
        stk.length < (runRed stk ((insertTrees γ t0 ts).take p)).length) := by
  intro γ
  induction γ with
  | nil =>
    intro t0 ts stk _ hts _ ht0s ht0n _
    have hts0 : ts = [] := List.eq_nil_of_length_eq_zero hts
    subst hts0
    have hspec : posList t0 = 0 ∧ runRed stk t0 = stk ∧
        ∀ p ≤ t0.length, ∃ extra, runRed stk (t0.take p) = extra ++ stk := by
      cases stk with
      | nil =>
        obtain ⟨n, hn⟩ := ht0n rfl
        have h := treeWalks_spec n none t0 hn
        exact ⟨h.2.1, h.2.2 [] (fun _ _ h => nomatch h)⟩
      | cons t rest =>
        obtain ⟨n, hn⟩ := ht0s t rest rfl
        have h := treeWalks_spec n (some (opp t)) t0 hn
        exact ⟨h.2.1, h.2.2 (t :: rest) (fun t' _ h' => by
          have := (List.cons.inj h').1; subst this; rfl)⟩
    refine ⟨by simpa [insertTrees] using hspec.2.1,
      by simp [insertTrees, hspec.1, posList_nil],
      by simp [insertTrees],
      fun p hp => hspec.2.2 p hp,
      fun p hp1 hp2 => by simp [insertTrees] at hp2; omega⟩
  | cons s rest ih =>
    intro t0 ts stk hnr hts hhead ht0s ht0n hts_mem
    cases ts with
    | nil => simp at hts
    | cons t1 ts' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hts
      have ht0_spec : posList t0 = 0 ∧ runRed stk t0 = stk ∧
          ∀ p ≤ t0.length, ∃ extra, runRed stk (t0.take p) = extra ++ stk := by
        cases stk with
        | nil =>
          obtain ⟨n, hn⟩ := ht0n rfl
          have h := treeWalks_spec n none t0 hn
          exact ⟨h.2.1, h.2.2 [] (fun _ _ h => nomatch h)⟩
        | cons t r =>
          obtain ⟨n, hn⟩ := ht0s t r rfl
          have h := treeWalks_spec n (some (opp t)) t0 hn
          exact ⟨h.2.1, h.2.2 (t :: r) (fun t' _ h' => by
            have := (List.cons.inj h').1; subst this; rfl)⟩
      have hpush : pushRed stk s = s :: stk := by
        cases stk with
        | nil => rfl
        | cons t r =>
          have hne : s ≠ opp t := by
            have := hhead t r rfl
            simpa using this
          simp [pushRed, hne]
      have hnr_rest : isNonRev rest = true := by
        cases rest with
        | nil => rfl
        | cons s' rest' => exact ((isNonRev_cons_cons s s' rest').mp hnr).2
      have hhead_rest : ∀ t r, s :: stk = t :: r → rest.head? ≠ some (opp t) := by
        intro t r heq
        have ht : t = s := (List.cons.inj heq).1.symm
        rw [ht]
        cases rest with
        | nil => simp
        | cons s' rest' =>
          have hne := ((isNonRev_cons_cons s s' rest').mp hnr).1
          simp [hne]
      have ht1_mem : ∃ n, t1 ∈ treeWalks (some (opp s)) n := by
        have := hts_mem ⟨0, by simp⟩
        simpa using this
      have hrec := ih t1 ts' (s :: stk) hnr_rest hts hhead_rest
        (fun t r heq => by have ht : t = s := (List.cons.inj heq).1.symm; rw [ht]; exact ht1_mem)
        (fun h => nomatch h)
        (fun j => by
          have := hts_mem ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          simpa using this)
      obtain ⟨hred_r, hpos_r, hlen_r, hpref_r, _⟩ := hrec
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [insertTrees]
        rw [runRed_append, ht0_spec.2.1, runRed_cons, hpush, hred_r]
        simp [List.reverse_cons, List.append_assoc]
      · simp only [insertTrees]
        rw [posList_append_eq, ht0_spec.1, zero_add]
        funext j
        rw [posList_cons, posList_cons, congrFun hpos_r j]
      · simp only [insertTrees, List.length_append, List.length_cons, List.map_cons, List.sum_cons,
          hlen_r]
        omega
      · intro p hp
        simp only [insertTrees] at hp ⊢
        by_cases hp0 : p ≤ t0.length
        · rw [List.take_append_of_le_length hp0]
          exact ht0_spec.2.2 p hp0
        · have hp' : p - t0.length - 1 ≤ (insertTrees rest t1 ts').length := by
            simp only [List.length_append, List.length_cons] at hp; omega
          have htake : (t0 ++ s :: insertTrees rest t1 ts').take p =
              t0 ++ s :: (insertTrees rest t1 ts').take (p - t0.length - 1) := by
            rw [List.take_append, List.take_of_length_le (by omega)]
            congr 1
            have : p - t0.length = (p - t0.length - 1) + 1 := by omega
            conv_lhs => rw [this, List.take_succ_cons]
          rw [htake, runRed_append, ht0_spec.2.1, runRed_cons, hpush]
          obtain ⟨extra, hex⟩ := hpref_r (p - t0.length - 1) hp'
          exact ⟨extra ++ [s], by rw [hex, List.append_assoc]; rfl⟩
      · intro p hp1 hp2
        simp only [insertTrees] at hp2 ⊢
        have hp' : p - t0.length - 1 ≤ (insertTrees rest t1 ts').length := by
          simp only [List.length_append, List.length_cons] at hp2; omega
        have htake : (t0 ++ s :: insertTrees rest t1 ts').take p =
            t0 ++ s :: (insertTrees rest t1 ts').take (p - t0.length - 1) := by
          rw [List.take_append, List.take_of_length_le (by omega)]
          congr 1
          have : p - t0.length = (p - t0.length - 1) + 1 := by omega
          conv_lhs => rw [this, List.take_succ_cons]
        rw [htake, runRed_append, ht0_spec.2.1, runRed_cons, hpush]
        obtain ⟨extra, hex⟩ := hpref_r (p - t0.length - 1) hp'
        rw [hex]
        simp; omega

private lemma insertTrees_injective {k : ℕ} :
    ∀ (γ₁ γ₂ : List (Step k)) (t0₁ t0₂ : List (Step k)) (ts₁ ts₂ : List (List (Step k)))
      (stk : List (Step k)),
      isNonRev γ₁ = true → isNonRev γ₂ = true →
      (hts1 : ts₁.length = γ₁.length) → (hts2 : ts₂.length = γ₂.length) →
      (∀ t r, stk = t :: r → γ₁.head? ≠ some (opp t)) →
      (∀ t r, stk = t :: r → γ₂.head? ≠ some (opp t)) →
      (∀ t r, stk = t :: r → ∃ n, t0₁ ∈ treeWalks (some (opp t)) n) →
      (∀ t r, stk = t :: r → ∃ n, t0₂ ∈ treeWalks (some (opp t)) n) →
      (stk = [] → ∃ n, t0₁ ∈ treeWalks none n) →
      (stk = [] → ∃ n, t0₂ ∈ treeWalks none n) →
      (∀ j : Fin γ₁.length, ∃ n, (ts₁[j.val]'(by rw [hts1]; exact j.isLt)) ∈ treeWalks (some (opp (γ₁[j.val]'j.isLt))) n) →
      (∀ j : Fin γ₂.length, ∃ n, (ts₂[j.val]'(by rw [hts2]; exact j.isLt)) ∈ treeWalks (some (opp (γ₂[j.val]'j.isLt))) n) →
      insertTrees γ₁ t0₁ ts₁ = insertTrees γ₂ t0₂ ts₂ →
      γ₁ = γ₂ ∧ t0₁ = t0₂ ∧ ts₁ = ts₂ := by
  intro γ₁
  induction γ₁ with
  | nil =>
    intro γ₂ t0₁ t0₂ ts₁ ts₂ stk hnr1 hnr2 hts1 hts2 hh1 hh2 ht0s1 ht0s2 ht0n1 ht0n2 hm1 hm2 heq
    have hsp1 := insertTrees_spec [] t0₁ ts₁ stk hnr1 hts1 hh1 ht0s1 ht0n1 hm1
    have hsp2 := insertTrees_spec γ₂ t0₂ ts₂ stk hnr2 hts2 hh2 ht0s2 ht0n2 hm2
    have hrev : [].reverse ++ stk = γ₂.reverse ++ stk := by
      rw [← hsp1.1, ← hsp2.1, heq]
    have hγ2 : γ₂ = [] := by
      have := List.append_cancel_right hrev
      simpa using (congrArg List.reverse this).symm
    subst hγ2
    have hts1_nil : ts₁ = [] := List.eq_nil_of_length_eq_zero hts1
    have hts2_nil : ts₂ = [] := List.eq_nil_of_length_eq_zero hts2
    subst hts1_nil hts2_nil
    simp [insertTrees] at heq
    exact ⟨rfl, heq, rfl⟩
  | cons s₁ rest₁ ih =>
    intro γ₂ t0₁ t0₂ ts₁ ts₂ stk hnr1 hnr2 hts1 hts2 hh1 hh2 ht0s1 ht0s2 ht0n1 ht0n2 hm1 hm2 heq
    have hsp1 := insertTrees_spec (s₁ :: rest₁) t0₁ ts₁ stk hnr1 hts1 hh1 ht0s1 ht0n1 hm1
    have hsp2 := insertTrees_spec γ₂ t0₂ ts₂ stk hnr2 hts2 hh2 ht0s2 ht0n2 hm2
    have hrev : (s₁ :: rest₁).reverse ++ stk = γ₂.reverse ++ stk := by
      rw [← hsp1.1, ← hsp2.1, heq]
    have hγ_eq : s₁ :: rest₁ = γ₂ := by
      have := List.append_cancel_right hrev
      simpa using congrArg List.reverse this
    subst hγ_eq
    cases ts₁ with
    | nil => simp at hts1
    | cons t1₁ ts₁' =>
      cases ts₂ with
      | nil => simp at hts2
      | cons t1₂ ts₂' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hts1 hts2
        -- First show t0₁.length = t0₂.length using last time stack length = stk.length!
        have ht0_run1 : runRed stk ((insertTrees (s₁ :: rest₁) t0₁ (t1₁ :: ts₁')).take t0₁.length) = stk := by
          simp only [insertTrees]
          rw [List.take_append_of_le_length (le_refl _), List.take_length]
          cases stk with
          | nil =>
            obtain ⟨n, hn⟩ := ht0n1 rfl
            exact (treeWalks_spec n none t0₁ hn).2.2 [] (fun _ _ h => nomatch h) |>.1
          | cons t r =>
            obtain ⟨n, hn⟩ := ht0s1 t r rfl
            exact (treeWalks_spec n (some (opp t)) t0₁ hn).2.2 (t :: r)
              (fun t' _ h' => by have := (List.cons.inj h').1; subst this; rfl) |>.1
        have ht0_run2 : runRed stk ((insertTrees (s₁ :: rest₁) t0₂ (t1₂ :: ts₂')).take t0₂.length) = stk := by
          simp only [insertTrees]
          rw [List.take_append_of_le_length (le_refl _), List.take_length]
          cases stk with
          | nil =>
            obtain ⟨n, hn⟩ := ht0n2 rfl
            exact (treeWalks_spec n none t0₂ hn).2.2 [] (fun _ _ h => nomatch h) |>.1
          | cons t r =>
            obtain ⟨n, hn⟩ := ht0s2 t r rfl
            exact (treeWalks_spec n (some (opp t)) t0₂ hn).2.2 (t :: r)
              (fun t' _ h' => by have := (List.cons.inj h').1; subst this; rfl) |>.1
        have ht0_len : t0₁.length = t0₂.length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt' := hsp1.2.2.2.2 t0₂.length hlt (by rw [heq]; simp [insertTrees])
            rw [heq, ht0_run2] at hlt'
            exact Nat.lt_irrefl _ hlt'
          · have hlt' := hsp2.2.2.2.2 t0₁.length hgt (by rw [← heq]; simp [insertTrees])
            rw [← heq, ht0_run1] at hlt'
            exact Nat.lt_irrefl _ hlt'
        simp only [insertTrees] at heq
        have ht0_eq : t0₁ = t0₂ := by
          have := congrArg (List.take t0₁.length) heq
          rw [List.take_append_of_le_length (le_refl _), List.take_length,
            ht0_len, List.take_append_of_le_length (le_refl _), List.take_length] at this
          exact this
        subst ht0_eq
        have htail : insertTrees rest₁ t1₁ ts₁' = insertTrees rest₁ t1₂ ts₂' :=
          (List.cons.inj (List.append_cancel_left heq)).2
        have hnr_rest : isNonRev rest₁ = true := by
          cases rest₁ with
          | nil => rfl
          | cons s' r' => exact ((isNonRev_cons_cons s₁ s' r').mp hnr1).2
        have hhead_rest : ∀ t r, s₁ :: stk = t :: r → rest₁.head? ≠ some (opp t) := by
          intro t r h
          have ht : t = s₁ := (List.cons.inj h).1.symm
          rw [ht]
          cases rest₁ with
          | nil => simp
          | cons s' r' => simp [((isNonRev_cons_cons s₁ s' r').mp hnr1).1]
        have hrec := ih rest₁ t1₁ t1₂ ts₁' ts₂' (s₁ :: stk) hnr_rest hnr_rest hts1 hts2
          hhead_rest hhead_rest
          (fun t r h => by
            have ht : t = s₁ := (List.cons.inj h).1.symm; rw [ht]
            simpa using hm1 ⟨0, by simp⟩)
          (fun t r h => by
            have ht : t = s₁ := (List.cons.inj h).1.symm; rw [ht]
            simpa using hm2 ⟨0, by simp⟩)
          (fun h => nomatch h) (fun h => nomatch h)
          (fun j => by simpa using hm1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          (fun j => by simpa using hm2 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          htail
        exact ⟨rfl, rfl, by rw [hrec.2.1, hrec.2.2]⟩

private lemma backtracking_bound {k : ℕ} (hk : 2 ≤ k) (Gbound : ℝ)
    (hG : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((closedWalks n k).card : ℝ) * (1 / (2 * (k : ℝ))) ^ n ≤ Gbound)
    (M : ℕ) :
    ((2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 2)) *
      ∑ ℓ ∈ Finset.range (M + 1), ((nrClosedFinset ℓ k).card : ℝ) * (1 / (2 * (k : ℝ) - 1)) ^ ℓ ≤ Gbound := by
  classical
  let s₀ : Step k := (⟨0, by omega⟩, true)
  let x : ℝ := 1 / (2 * (k : ℝ))
  have hxpos : 0 < x := by positivity
  let A : ℕ → ℝ := fun K => ∑ i ∈ Finset.range (K + 1), ((treeWalks (none : Option (Step k)) i).card : ℝ) * x ^ i
  let B : ℕ → ℝ := fun K => ∑ i ∈ Finset.range (K + 1), ((treeWalks (some s₀) i).card : ℝ) * x ^ i
  -- For every K, A K * ∑_{ℓ ≤ M} r_ℓ * (x * B K)^ℓ ≤ Gbound
  have hfin : ∀ K : ℕ, A K * ∑ ℓ ∈ Finset.range (M + 1),
      ((nrClosedFinset ℓ k).card : ℝ) * (x * B K) ^ ℓ ≤ Gbound := by
    intro K
    let N := M + (M + 1) * K
    refine le_trans ?_ (hG N)
    -- Map (ℓ, γ, t0, ts) with ℓ ≤ M, γ ∈ nrClosedFinset ℓ k, t0 ∈ treeWalks none (≤ K), ts_j ∈ treeWalks (some (opp γ_j)) (≤ K)
    -- injectively into (n ≤ N, w ∈ closedWalks n k)
    let T0 := (i : Fin (K + 1)) × {w : List (Step k) // w ∈ treeWalks (none : Option (Step k)) i.val}
    let Ts (s : Step k) := (i : Fin (K + 1)) × {w : List (Step k) // w ∈ treeWalks (some (opp s)) i.val}
    let Src := (ℓ : Fin (M + 1)) ×
      (γ : {u : Fin ℓ.val → Step k // u ∈ nrClosedFinset ℓ.val k}) ×
      (T0 × ((j : Fin ℓ.val) → Ts (γ.1 j)))
    let Dst := (n : Fin (N + 1)) × {w : Fin n.val → Step k // w ∈ closedWalks n.val k}
    have htoDst_ex : ∃ toDst : Src → Dst, Function.Injective toDst ∧
        ∀ z : Src, x ^ (toDst z).1.val =
          x ^ z.2.2.1.1.val * (x ^ z.1.val * ∏ j : Fin z.1.val, x ^ (z.2.2.2 j).1.val) := by
      let toDst (z : Src) : Dst :=
        let ℓ := z.1
        let γ := z.2.1.1
        let γL := List.ofFn γ
        let t0 := z.2.2.1.2.1
        let tsL : List (List (Step k)) := List.ofFn (fun j : Fin ℓ.val => (z.2.2.2 j).2.1)
        let wL := insertTrees γL t0 tsL
        have hnr : isNonRev γL = true := (Finset.mem_filter.mp (Finset.mem_filter.mp z.2.1.2).1).2
        have hposγ : posList γL = 0 := (Finset.mem_filter.mp z.2.1.2).2
        have hsp := insertTrees_spec γL t0 tsL [] hnr (by simp [γL, tsL, ℓ])
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
          (fun _ => ⟨z.2.2.1.1.val, z.2.2.1.2.2⟩)
          (fun j => by
            refine ⟨(z.2.2.2 ⟨j.val, by simpa [γL] using j.isLt⟩).1.val, ?_⟩
            have hmem := (z.2.2.2 ⟨j.val, by simpa [γL] using j.isLt⟩).2.2
            simp only [γL, tsL, List.getElem_ofFn]
            exact hmem)
        have ht0_len : t0.length = z.2.2.1.1.val :=
          (treeWalks_spec z.2.2.1.1.val none t0 z.2.2.1.2.2).1
        have hts_sum : (tsL.map List.length).sum = ∑ j : Fin ℓ.val, (z.2.2.2 j).1.val := by
          have h1 : tsL.map List.length = List.ofFn (fun j : Fin ℓ.val => (z.2.2.2 j).1.val) := by
            apply List.ext_getElem
            · simp [tsL]
            · intro i hi1 hi2
              simp only [tsL, List.getElem_map, List.getElem_ofFn]
              exact (treeWalks_spec _ _ _ (z.2.2.2 ⟨i, by simpa [tsL] using hi1⟩).2.2).1
          rw [h1, List.sum_ofFn]
        have hwL_len : wL.length < N + 1 := by
          have hlen := hsp.2.2.1
          have hsum_le : ∑ j : Fin ℓ.val, (z.2.2.2 j).1.val ≤ ℓ.val * K := by
            calc ∑ j : Fin ℓ.val, (z.2.2.2 j).1.val
                ≤ ∑ _j : Fin ℓ.val, K := Finset.sum_le_sum (fun j _ => Nat.lt_succ_iff.mp (z.2.2.2 j).1.isLt)
              _ = ℓ.val * K := by simp
          have hℓ : ℓ.val ≤ M := Nat.lt_succ_iff.mp ℓ.isLt
          have ht0' : z.2.2.1.1.val ≤ K := Nat.lt_succ_iff.mp z.2.2.1.1.isLt
          have hγlen : γL.length = ℓ.val := List.length_ofFn
          have hmul : ℓ.val * K ≤ M * K := Nat.mul_le_mul_right K hℓ
          change wL.length < M + (M + 1) * K + 1
          rw [hlen, hγlen, ht0_len, hts_sum]
          nlinarith
        let w : Fin wL.length → Step k := fun i => wL.get i
        have hw_ofFn : List.ofFn w = wL := List.ofFn_get wL
        have hw_mem : w ∈ closedWalks wL.length k := by
          simp only [closedWalks, Finset.mem_filter, Finset.mem_univ, true_and, hw_ofFn]
          rw [hsp.2.1, hposγ]
        ⟨⟨wL.length, hwL_len⟩, ⟨w, hw_mem⟩⟩
      refine ⟨toDst, ?_, ?_⟩
      · intro z₁ z₂ heq
        have hwL_eq : insertTrees (List.ofFn z₁.2.1.1) z₁.2.2.1.2.1
              (List.ofFn (fun j => (z₁.2.2.2 j).2.1)) =
            insertTrees (List.ofFn z₂.2.1.1) z₂.2.2.1.2.1
              (List.ofFn (fun j => (z₂.2.2.2 j).2.1)) := by
          have h1 : List.ofFn (toDst z₁).2.1 = List.ofFn (toDst z₂).2.1 :=
            congrArg (fun d : Dst => List.ofFn d.2.1) heq
          have hl1 : List.ofFn (toDst z₁).2.1 =
              insertTrees (List.ofFn z₁.2.1.1) z₁.2.2.1.2.1 (List.ofFn (fun j => (z₁.2.2.2 j).2.1)) :=
            List.ofFn_get _
          have hl2 : List.ofFn (toDst z₂).2.1 =
              insertTrees (List.ofFn z₂.2.1.1) z₂.2.2.1.2.1 (List.ofFn (fun j => (z₂.2.2.2 j).2.1)) :=
            List.ofFn_get _
          rwa [hl1, hl2] at h1
        have hnr1 : isNonRev (List.ofFn z₁.2.1.1) = true :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp z₁.2.1.2).1).2
        have hnr2 : isNonRev (List.ofFn z₂.2.1.1) = true :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp z₂.2.1.2).1).2
        have hinj := insertTrees_injective _ _ _ _ _ _ [] hnr1 hnr2 (by simp) (by simp)
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
          (fun _ => ⟨z₁.2.2.1.1.val, z₁.2.2.1.2.2⟩)
          (fun _ => ⟨z₂.2.2.1.1.val, z₂.2.2.1.2.2⟩)
          (fun j => ⟨(z₁.2.2.2 ⟨j.val, by simpa using j.isLt⟩).1.val, by
            simp only [List.getElem_ofFn]; exact (z₁.2.2.2 ⟨j.val, by simpa using j.isLt⟩).2.2⟩)
          (fun j => ⟨(z₂.2.2.2 ⟨j.val, by simpa using j.isLt⟩).1.val, by
            simp only [List.getElem_ofFn]; exact (z₂.2.2.2 ⟨j.val, by simpa using j.isLt⟩).2.2⟩)
          hwL_eq
        rcases z₁ with ⟨ℓ₁, ⟨γ₁, hγ₁⟩, ⟨⟨i0₁, ⟨t0₁, ht0₁⟩⟩, ts₁⟩⟩
        rcases z₂ with ⟨ℓ₂, ⟨γ₂, hγ₂⟩, ⟨⟨i0₂, ⟨t0₂, ht0₂⟩⟩, ts₂⟩⟩
        dsimp only at hinj
        have hℓ_eq : ℓ₁ = ℓ₂ := by
          apply Fin.ext
          have := congrArg List.length hinj.1
          simpa using this
        subst hℓ_eq
        have hγ_eq : γ₁ = γ₂ := List.ofFn_injective hinj.1
        subst hγ_eq
        have ht0_eq : t0₁ = t0₂ := hinj.2.1
        subst ht0_eq
        have hi0_eq : i0₁ = i0₂ := by
          apply Fin.ext
          have h1 := (treeWalks_spec i0₁.val none t0₁ ht0₁).1
          have h2 := (treeWalks_spec i0₂.val none t0₁ ht0₂).1
          omega
        subst hi0_eq
        have hts_eq : ts₁ = ts₂ := by
          funext j
          have hw_eq : (ts₁ j).2.1 = (ts₂ j).2.1 := by
            have := congrArg (fun l => l[j.val]?) hinj.2.2
            simpa using this
          have hi_eq : (ts₁ j).1 = (ts₂ j).1 := by
            apply Fin.ext
            have h1 := (treeWalks_spec (ts₁ j).1.val (some (opp (γ₁ j))) (ts₁ j).2.1 (ts₁ j).2.2).1
            have h2 := (treeWalks_spec (ts₂ j).1.val (some (opp (γ₁ j))) (ts₂ j).2.1 (ts₂ j).2.2).1
            rw [hw_eq] at h1
            omega
          rcases hts1j : ts₁ j with ⟨a1, ⟨b1, hb1⟩⟩
          rcases hts2j : ts₂ j with ⟨a2, ⟨b2, hb2⟩⟩
          rw [hts1j, hts2j] at hw_eq hi_eq
          dsimp only at hw_eq hi_eq
          subst hi_eq hw_eq
          rfl
        subst hts_eq
        rfl
      · intro z
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← pow_add]
        congr 1
        have hnr : isNonRev (List.ofFn z.2.1.1) = true :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp z.2.1.2).1).2
        have hsp := insertTrees_spec (List.ofFn z.2.1.1) z.2.2.1.2.1
          (List.ofFn (fun j => (z.2.2.2 j).2.1)) [] hnr (by simp)
          (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
          (fun _ => ⟨z.2.2.1.1.val, z.2.2.1.2.2⟩)
          (fun j => ⟨(z.2.2.2 ⟨j.val, by simpa using j.isLt⟩).1.val, by
            simp only [List.getElem_ofFn]; exact (z.2.2.2 ⟨j.val, by simpa using j.isLt⟩).2.2⟩)
        have ht0_len : z.2.2.1.2.1.length = z.2.2.1.1.val :=
          (treeWalks_spec _ none _ z.2.2.1.2.2).1
        have hts_sum : ((List.ofFn (fun j => (z.2.2.2 j).2.1)).map List.length).sum =
            ∑ j : Fin z.1.val, (z.2.2.2 j).1.val := by
          have h1 : (List.ofFn (fun j => (z.2.2.2 j).2.1)).map List.length =
              List.ofFn (fun j : Fin z.1.val => (z.2.2.2 j).1.val) := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp only [List.getElem_map, List.getElem_ofFn]
              exact (treeWalks_spec _ _ _ (z.2.2.2 ⟨i, by simpa using hi1⟩).2.2).1
          rw [h1, List.sum_ofFn]
        change (insertTrees (List.ofFn z.2.1.1) z.2.2.1.2.1
          (List.ofFn (fun j => (z.2.2.2 j).2.1))).length = _
        rw [hsp.2.2.1, List.length_ofFn, ht0_len, hts_sum]
        omega
    obtain ⟨toDst, htoDst_inj, hwt_eq⟩ := htoDst_ex
    have hT0_sum : ∑ t : T0, x ^ t.1.val = A K := by
      rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range
        (fun i => ∑ _w : {w : List (Step k) // w ∈ treeWalks none i}, x ^ i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hTs_sum : ∀ s : Step k, ∑ t : Ts s, x ^ t.1.val = B K := by
      intro s
      rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range
        (fun i => ∑ _w : {w : List (Step k) // w ∈ treeWalks (some (opp s)) i}, x ^ i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        (card_treeWalks_some_eq i (opp s) s₀).1]
    have hlhs : ∑ z : Src, x ^ (toDst z).1.val =
        A K * ∑ ℓ ∈ Finset.range (M + 1), ((nrClosedFinset ℓ k).card : ℝ) * (x * B K) ^ ℓ := by
      simp_rw [hwt_eq]
      rw [Fintype.sum_sigma, Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun ℓ =>
          ∑ q : (γ : {u : Fin ℓ → Step k // u ∈ nrClosedFinset ℓ k}) ×
            (T0 × ((j : Fin ℓ) → Ts (γ.1 j))),
            x ^ q.2.1.1.val * (x ^ ℓ * ∏ j : Fin ℓ, x ^ (q.2.2 j).1.val))]
      apply Finset.sum_congr rfl
      intro ℓ _
      rw [Fintype.sum_sigma]
      have hinner : ∀ γ : {u : Fin ℓ → Step k // u ∈ nrClosedFinset ℓ k},
          ∑ p : T0 × ((j : Fin ℓ) → Ts (γ.1 j)),
            x ^ p.1.1.val * (x ^ ℓ * ∏ j : Fin ℓ, x ^ (p.2 j).1.val) =
          A K * (x * B K) ^ ℓ := by
        intro γ
        rw [Fintype.sum_prod_type]
        have hprodB : ∑ f : (j : Fin ℓ) → Ts (γ.1 j), ∏ j : Fin ℓ, x ^ (f j).1.val = (B K) ^ ℓ := by
          rw [← Fintype.prod_sum (fun (j : Fin ℓ) (t : Ts (γ.1 j)) => x ^ t.1.val)]
          simp [hTs_sum]
        simp_rw [← Finset.mul_sum, hprodB, ← Finset.sum_mul, hT0_sum, mul_pow]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring
    have hrhs : ∑ y : Dst, x ^ y.1.val =
        ∑ n ∈ Finset.range (N + 1), ((closedWalks n k).card : ℝ) * x ^ n := by
      rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range
        (fun n => ∑ _w : {w : Fin n → Step k // w ∈ closedWalks n k}, x ^ n)]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [← hlhs, ← hrhs]
    calc ∑ z : Src, x ^ (toDst z).1.val
        = ∑ y ∈ Finset.univ.image toDst, x ^ y.1.val :=
          (Finset.sum_image (f := fun y : Dst => x ^ y.1.val) (fun a _ b _ h => htoDst_inj h)).symm
      _ ≤ ∑ y : Dst, x ^ y.1.val :=
          Finset.sum_le_univ_sum_of_nonneg (fun y => pow_nonneg hxpos.le _)
  -- Pass K → ∞
  have hAlim := treeWalks_A_tendsto hk
  have hBlim := treeWalks_B_tendsto hk
  have hxB : Tendsto (fun K => x * B K) atTop (𝓝 (1 / (2 * (k : ℝ) - 1))) := by
    have h1 := hBlim.const_mul x
    have h2 : x * (2 * (k : ℝ) / (2 * (k : ℝ) - 1)) = 1 / (2 * (k : ℝ) - 1) := by
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      simp only [x]; field_simp
    rwa [h2] at h1
  have hlim_all : Tendsto (fun K => A K * ∑ ℓ ∈ Finset.range (M + 1),
        ((nrClosedFinset ℓ k).card : ℝ) * (x * B K) ^ ℓ) atTop
      (𝓝 (((2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 2)) *
        ∑ ℓ ∈ Finset.range (M + 1), ((nrClosedFinset ℓ k).card : ℝ) * (1 / (2 * (k : ℝ) - 1)) ^ ℓ)) := by
    apply hAlim.mul
    apply tendsto_finsetSum
    intro ℓ _
    exact tendsto_const_nhds.mul (hxB.pow ℓ)
  exact le_of_tendsto hlim_all (Eventually.of_forall hfin)

/-! ## Section 5: Multinomial count and 1D integral bound for SRW Green function -/

-- Multinomial counting: number of functions Fin N → α with prescribed fiber sizes
private lemma card_fiber_profile {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (N : ℕ) (m : α → ℕ), ∑ a : α, m a = N →
      (Finset.univ.filter (fun u : Fin N → α => ∀ a : α, (Finset.univ.filter (fun i => u i = a)).card = m a)).card *
        ∏ a : α, (m a).factorial = N.factorial := by
  intro N
  induction N with
  | zero =>
    intro m hm
    have hm0 : ∀ a : α, m a = 0 := fun a =>
      Nat.eq_zero_of_le_zero (hm ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    have hall : Finset.univ.filter (fun u : Fin 0 → α =>
        ∀ a : α, (Finset.univ.filter (fun i => u i = a)).card = m a) = Finset.univ := by
      ext u; simp [hm0]
    rw [hall, Finset.card_univ, Fintype.card_unique]
    simp [hm0]
  | succ N ih =>
    intro m hm
    -- Partition by u (Fin.last N) = b (must have m b ≥ 1)
    let S := Finset.univ.filter (fun u : Fin (N + 1) → α =>
      ∀ a : α, (Finset.univ.filter (fun i => u i = a)).card = m a)
    have hpart : S.card = ∑ b ∈ Finset.univ.filter (fun b : α => 0 < m b),
        (S.filter (fun u => u (Fin.last N) = b)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hu
          refine ⟨u (Fin.last N), ?_, hu, rfl⟩
          have h := (Finset.mem_filter.mp hu).2 (u (Fin.last N))
          rw [← h]
          exact Finset.card_pos.mpr ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        · rintro ⟨_, _, hu, _⟩; exact hu
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
    have hstep : ∀ b ∈ Finset.univ.filter (fun b : α => 0 < m b),
        (S.filter (fun u => u (Fin.last N) = b)).card * ∏ a : α, (m a).factorial =
        m b * N.factorial := by
      intro b hb
      have hmb : 0 < m b := (Finset.mem_filter.mp hb).2
      let m' : α → ℕ := Function.update m b (m b - 1)
      have hm'_sum : ∑ a : α, m' a = N := by
        have h1 : ∑ a : α, m' a + m b = ∑ a : α, m a + (m b - 1) := by
          rw [← Finset.add_sum_erase _ m' (Finset.mem_univ b),
              ← Finset.add_sum_erase _ m (Finset.mem_univ b)]
          have heq : ∑ a ∈ Finset.univ.erase b, m' a = ∑ a ∈ Finset.univ.erase b, m a := by
            apply Finset.sum_congr rfl
            intro a ha
            simp [m', (Finset.mem_erase.mp ha).1]
          simp only [m', Function.update_self]
          rw [heq]; ring
        omega
      have hbij : (S.filter (fun u => u (Fin.last N) = b)).card =
          (Finset.univ.filter (fun v : Fin N → α =>
            ∀ a : α, (Finset.univ.filter (fun i => v i = a)).card = m' a)).card := by
        refine Finset.card_bij (fun u _ => Fin.init u) ?_ ?_ ?_
        · intro u hu
          have huS := (Finset.mem_filter.mp hu).1
          have hulast := (Finset.mem_filter.mp hu).2
          have huprof := (Finset.mem_filter.mp huS).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro a
          have hsplit : (Finset.univ.filter (fun i : Fin (N + 1) => u i = a)).card =
              (Finset.univ.filter (fun i : Fin N => Fin.init u i = a)).card +
                (if b = a then 1 else 0) := by
            have h1 : (Finset.univ.filter (fun i : Fin (N + 1) => u i = a)).card =
                ∑ i : Fin (N + 1), if u i = a then 1 else 0 := by
              rw [Finset.card_filter]
            rw [h1, Fin.sum_univ_castSucc, hulast]
            simp only [Fin.init]
            rw [← Finset.card_filter]
            rfl
          have ha_eq := huprof a
          rw [hsplit] at ha_eq
          by_cases hab : a = b
          · subst hab; simp only [m', Function.update_self, ↓reduceIte] at ha_eq ⊢; omega
          · have hba : b ≠ a := Ne.symm hab
            simp only [m', Function.update_of_ne hab, hba, ↓reduceIte, add_zero] at ha_eq ⊢
            exact ha_eq
        · intro u₁ hu₁ u₂ hu₂ hinit
          have hl1 := (Finset.mem_filter.mp hu₁).2
          have hl2 := (Finset.mem_filter.mp hu₂).2
          rw [← Fin.snoc_init_self u₁, ← Fin.snoc_init_self u₂, hinit, hl1, hl2]
        · intro v hv
          have hvprof := (Finset.mem_filter.mp hv).2
          refine ⟨Fin.snoc v b, Finset.mem_filter.mpr ⟨?_, by simp⟩, by simp⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          intro a
          have h1 : (Finset.univ.filter (fun i : Fin (N + 1) => (Fin.snoc v b : Fin (N + 1) → α) i = a)).card =
              ∑ i : Fin (N + 1), if (Fin.snoc v b : Fin (N + 1) → α) i = a then 1 else 0 :=
            Finset.card_filter _ _
          rw [h1, Fin.sum_univ_castSucc, Fin.snoc_last]
          simp only [Fin.snoc_castSucc, ← Finset.card_filter, hvprof a]
          by_cases hab : a = b
          · subst hab; simp only [m', Function.update_self, ↓reduceIte]; omega
          · have hba : b ≠ a := Ne.symm hab
            simp only [m', Function.update_of_ne hab, hba, ↓reduceIte, add_zero]
      have hprod : ∏ a : α, (m a).factorial = m b * ∏ a : α, (m' a).factorial := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
        have heq : ∏ a ∈ Finset.univ.erase b, (m' a).factorial =
            ∏ a ∈ Finset.univ.erase b, (m a).factorial := by
          apply Finset.prod_congr rfl
          intro a ha; simp [m', (Finset.mem_erase.mp ha).1]
        rw [heq]
        simp only [m', Function.update_self]
        have hfac : (m b).factorial = m b * (m b - 1).factorial := by
          cases h : m b with
          | zero => omega
          | succ r => simp [Nat.factorial_succ]
        rw [hfac]; ring
      rw [hbij, hprod]
      have hih := ih m' hm'_sum
      calc _ = m b * ((Finset.univ.filter (fun v : Fin N → α =>
            ∀ a : α, (Finset.univ.filter (fun i => v i = a)).card = m' a)).card *
              ∏ a : α, (m' a).factorial) := by ring
        _ = m b * N.factorial := by rw [hih]
    rw [hpart, Finset.sum_mul, Finset.sum_congr rfl hstep, ← Finset.sum_mul]
    have hsum_m : ∑ b ∈ Finset.univ.filter (fun b : α => 0 < m b), m b = N + 1 := by
      rw [← hm]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro b _ hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hb
      exact hb
    rw [hsum_m, Nat.factorial_succ]

private lemma card_closedWalks_odd (m k : ℕ) : (closedWalks (2 * m + 1) k).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  have hpos : posList (List.ofFn u) = 0 := (Finset.mem_filter.mp hu).2
  have hsum : ∑ j : Fin k, posList (List.ofFn u) j = 0 := by rw [hpos]; simp
  have hpar : ∀ l : List (Step k), (∑ j : Fin k, posList l j) % 2 = (l.length : ℤ) % 2 := by
    intro l
    induction l with
    | nil => simp [posList_nil]
    | cons s rest ih =>
      simp only [posList_cons, Finset.sum_add_distrib, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hs : ∑ j : Fin k, stepVec s j = if s.2 then 1 else -1 := by
        rw [Finset.sum_eq_single s.1]
        · simp [stepVec]
        · intro j _ hj; simp [stepVec, hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hs]
      cases s.2 <;> simp <;> omega
  have hp := hpar (List.ofFn u)
  rw [hsum, List.length_ofFn] at hp
  omega

private lemma closedWalks_even_formula (n k : ℕ) :
    ((closedWalks (2 * n) k).card : ℝ) / ((2 * n).factorial : ℝ) =
      ∑ c ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
          (fun c => ∑ j : Fin k, (c j).val = n),
        ∏ j : Fin k, (1 : ℝ) / (((c j).val.factorial : ℝ) ^ 2) := by
  classical
  -- A walk u : Fin (2 * n) → Step k is closed iff for each j, #(u⁻¹ (j, true)) = #(u⁻¹ (j, false))
  have hclosed_iff : ∀ u : Fin (2 * n) → Step k,
      posList (List.ofFn u) = 0 ↔
        ∀ j : Fin k,
          (Finset.univ.filter (fun i => u i = (j, true))).card =
            (Finset.univ.filter (fun i => u i = (j, false))).card := by
    intro u
    have hcoord : ∀ j : Fin k, posList (List.ofFn u) j =
        ((Finset.univ.filter (fun i => u i = (j, true))).card : ℤ) -
        ((Finset.univ.filter (fun i => u i = (j, false))).card : ℤ) := by
      intro j
      simp only [posList, List.map_ofFn, List.sum_ofFn, Finset.card_filter]
      push_cast
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases h : u i with ⟨j', b⟩
      simp only [Function.comp_apply]
      rw [h]
      by_cases hj : j = j'
      · subst hj; cases b <;> simp [stepVec]
      · simp [stepVec, hj, Ne.symm hj]
    constructor
    · intro h j
      have := congrFun h j
      rw [hcoord j] at this
      simp only [Pi.zero_apply] at this
      omega
    · intro h
      funext j
      rw [hcoord j, h j]
      simp
  let prof (u : Fin (2 * n) → Step k) (j : Fin k) : ℕ :=
    (Finset.univ.filter (fun i => u i = (j, true))).card
  have hprof_sum : ∀ u ∈ closedWalks (2 * n) k, ∑ j : Fin k, prof u j = n := by
    intro u hu
    have hc := (hclosed_iff u).mp (Finset.mem_filter.mp hu).2
    have htot : ∑ s : Step k, (Finset.univ.filter (fun i => u i = s)).card = 2 * n := by
      rw [← Finset.card_biUnion]
      · have : (Finset.univ : Finset (Step k)).biUnion (fun s => Finset.univ.filter (fun i => u i = s)) = Finset.univ := by
          ext i; simp
        rw [this, Finset.card_univ, Fintype.card_fin]
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    rw [Fintype.sum_prod_type] at htot
    have h2 : ∑ j : Fin k, ∑ b : Bool, (Finset.univ.filter (fun i => u i = (j, b))).card =
        2 * ∑ j : Fin k, prof u j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Fintype.sum_bool, prof, hc j]
      ring
    omega
  -- Partition closedWalks (2 * n) k by profile c : Fin k → Fin (n + 1)
  let Cset := (Finset.univ : Finset (Fin k → Fin (n + 1))).filter (fun c => ∑ j : Fin k, (c j).val = n)
  let toC (u : Fin (2 * n) → Step k) : Fin k → Fin (n + 1) :=
    fun j => ⟨min (prof u j) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hmaps : ∀ u ∈ closedWalks (2 * n) k, toC u ∈ Cset := by
    intro u hu
    have hs := hprof_sum u hu
    simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hle : ∀ j : Fin k, prof u j ≤ n := fun j =>
      hs ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have heq : ∀ j : Fin k, (toC u j).val = prof u j := fun j => Nat.min_eq_left (hle j)
    simp_rw [heq]; exact hs
  have hpart : (closedWalks (2 * n) k).card =
      ∑ c ∈ Cset, ((closedWalks (2 * n) k).filter (fun u => toC u = c)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hu => ⟨toC u, hmaps u hu, hu, rfl⟩, fun ⟨_, _, hu, _⟩ => hu⟩
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c hc
  have hcsum : ∑ j : Fin k, (c j).val = n := (Finset.mem_filter.mp hc).2
  let m : Step k → ℕ := fun s => (c s.1).val
  have hmsum : ∑ s : Step k, m s = 2 * n := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, m]
    have : ∑ j : Fin k, ((c j).val + (c j).val) = 2 * ∑ j : Fin k, (c j).val := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    omega
  have hfib_eq : (closedWalks (2 * n) k).filter (fun u => toC u = c) =
      Finset.univ.filter (fun u : Fin (2 * n) → Step k =>
        ∀ s : Step k, (Finset.univ.filter (fun i => u i = s)).card = m s) := by
    ext u
    simp only [closedWalks, Finset.mem_filter, Finset.mem_univ, true_and, hclosed_iff]
    constructor
    · rintro ⟨hbal, htoC⟩ ⟨j, b⟩
      have hle : prof u j ≤ n := by
        have hs := hprof_sum u (by
          simp only [closedWalks, Finset.mem_filter, Finset.mem_univ, true_and, hclosed_iff]
          exact hbal)
        exact hs ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hcj : prof u j = (c j).val := by
        have := congrArg Fin.val (congrFun htoC j)
        simpa [toC, Nat.min_eq_left hle] using this
      cases b
      · rw [← hbal j]; exact hcj
      · exact hcj
    · intro hprof
      refine ⟨fun j => by rw [hprof (j, true), hprof (j, false)], ?_⟩
      funext j
      apply Fin.ext
      have h1 : prof u j = (c j).val := hprof (j, true)
      have hle : (c j).val ≤ n := Nat.lt_succ_iff.mp (c j).isLt
      simp [toC, h1, Nat.min_eq_left hle]
  rw [hfib_eq]
  have hmult := card_fiber_profile (2 * n) m hmsum
  have hprod_m : ∏ s : Step k, (m s).factorial = ∏ j : Fin k, ((c j).val.factorial) ^ 2 := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro j _
    simp [m, sq]
  rw [hprod_m] at hmult
  have hfac_pos : (0 : ℝ) < ((2 * n).factorial : ℝ) := by positivity
  have hprod_pos : (0 : ℝ) < ∏ j : Fin k, (((c j).val.factorial : ℝ) ^ 2) :=
    Finset.prod_pos (fun j _ => by positivity)
  have hmultR : ((Finset.univ.filter (fun u : Fin (2 * n) → Step k =>
        ∀ s : Step k, (Finset.univ.filter (fun i => u i = s)).card = m s)).card : ℝ) *
      ∏ j : Fin k, (((c j).val.factorial : ℝ) ^ 2) = ((2 * n).factorial : ℝ) := by
    exact_mod_cast hmult
  rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [div_eq_div_iff hfac_pos.ne' hprod_pos.ne']
  linarith

-- Truncated modified Bessel function I0_trunc N s = ∑_{m=0}^N (s/2)^{2m} / (m!)^2
private noncomputable def I0Trunc (N : ℕ) (s : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), (s / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2)

private lemma I0Trunc_nonneg (N : ℕ) (s : ℝ) : 0 ≤ I0Trunc N s :=
  Finset.sum_nonneg (fun m _ => by
    have : 0 ≤ (s / 2) ^ (2 * m) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    positivity)

private lemma sum_closedWalks_le_I0Trunc_pow (N k : ℕ) {t : ℝ} (ht : 0 ≤ t) (hk : 1 ≤ k) :
    ∑ n ∈ Finset.range (N + 1),
      ((closedWalks (2 * n) k).card : ℝ) / ((2 * n).factorial : ℝ) * (t / (2 * (k : ℝ))) ^ (2 * n) ≤
      (I0Trunc N (t / (k : ℝ))) ^ k := by
  classical
  have hterm : ∀ n ∈ Finset.range (N + 1),
      ((closedWalks (2 * n) k).card : ℝ) / ((2 * n).factorial : ℝ) * (t / (2 * (k : ℝ))) ^ (2 * n) =
      ∑ c ∈ (Finset.univ : Finset (Fin k → Fin (N + 1))).filter
          (fun c => ∑ j : Fin k, (c j).val = n),
        ∏ j : Fin k, ((t / (k : ℝ)) / 2) ^ (2 * (c j).val) / (((c j).val.factorial : ℝ) ^ 2) := by
    intro n hn
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [closedWalks_even_formula n k, Finset.sum_mul]
    -- Reindex Fin (n + 1) to Fin (N + 1) since ∑ c j = n implies c j ≤ n ≤ N
    refine Finset.sum_bij (fun c _ j => ⟨(c j).val, by omega⟩) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc
    · intro c₁ _ c₂ _ heq
      funext j
      exact Fin.ext (by simpa using congrArg Fin.val (congrFun heq j))
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hle : ∀ j : Fin k, (c j).val < n + 1 := fun j =>
        Nat.lt_succ_of_le (hc ▸ Finset.single_le_sum (f := fun j => (c j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      refine ⟨fun j => ⟨(c j).val, hle j⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hc
      · funext j; rfl
    · intro c hc
      have hcsum : ∑ j : Fin k, (c j).val = n := (Finset.mem_filter.mp hc).2
      have hdiv : (t / (k : ℝ)) / 2 = t / (2 * (k : ℝ)) := by ring
      simp_rw [hdiv]
      have hpow : (t / (2 * (k : ℝ))) ^ (2 * n) =
          ∏ j : Fin k, (t / (2 * (k : ℝ))) ^ (2 * (c j).val) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hcsum]
      rw [hpow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _; ring
  rw [Finset.sum_congr rfl hterm]
  have hRHS : (I0Trunc N (t / (k : ℝ))) ^ k =
      ∑ c : Fin k → Fin (N + 1),
        ∏ j : Fin k, ((t / (k : ℝ)) / 2) ^ (2 * (c j).val) / (((c j).val.factorial : ℝ) ^ 2) := by
    have hI0 : I0Trunc N (t / (k : ℝ)) =
        ∑ m : Fin (N + 1), ((t / (k : ℝ)) / 2) ^ (2 * m.val) / ((m.val.factorial : ℝ) ^ 2) := by
      unfold I0Trunc
      exact (Fin.sum_univ_eq_sum_range
        (fun m : ℕ => ((t / (k : ℝ)) / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2)) (N + 1)).symm
    calc (I0Trunc N (t / (k : ℝ))) ^ k
        = ∏ _j : Fin k, ∑ m : Fin (N + 1), ((t / (k : ℝ)) / 2) ^ (2 * m.val) / ((m.val.factorial : ℝ) ^ 2) := by
          rw [hI0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ c : Fin k → Fin (N + 1),
            ∏ j : Fin k, ((t / (k : ℝ)) / 2) ^ (2 * (c j).val) / (((c j).val.factorial : ℝ) ^ 2) :=
          Fintype.prod_sum _
  rw [hRHS, ← Finset.sum_biUnion]
  · apply Finset.sum_le_univ_sum_of_nonneg
    intro c
    exact Finset.prod_nonneg (fun j _ => by
      have : 0 ≤ ((t / (k : ℝ)) / 2) ^ (2 * (c j).val) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      positivity)
  · intro n₁ _ n₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hne ((Finset.mem_filter.mp hc1).2.symm.trans (Finset.mem_filter.mp hc2).2)

private lemma I0Trunc_le_exp_sq (N : ℕ) {s : ℝ} (_hs : 0 ≤ s) :
    I0Trunc N s ≤ Real.exp (s ^ 2 / 4) := by
  have h1 : I0Trunc N s ≤ ∑ m ∈ Finset.range (N + 1), (s ^ 2 / 4) ^ m / (m.factorial : ℝ) := by
    apply Finset.sum_le_sum
    intro m _
    have hnum : (s / 2) ^ (2 * m) = (s ^ 2 / 4) ^ m := by
      rw [pow_mul]; congr 1; ring
    rw [hnum]
    have hmfac : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hsq : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (pow_nonneg (by positivity) m) (by positivity) hsq
  exact h1.trans (Real.sum_le_exp_of_nonneg (by positivity) (N + 1))

private lemma centralBinom_bound (m : ℕ) :
    ((2 * m).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) ≤ (4 : ℝ) ^ (2 * m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hrec : (2 * (m + 1)).choose (m + 1) * (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
      have h1 := Nat.choose_succ_right_eq (2 * m + 1) m
      have h2 := Nat.choose_succ_left (2 * m + 1) m
      -- Direct via factorial identity
      have hfac := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
      have hfac0 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      have heq1 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
      have heq2 : 2 * m - m = m := by omega
      rw [heq1] at hfac; rw [heq2] at hfac0
      have hpos : 0 < m.factorial * m.factorial * (m + 1) := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hstep : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hm1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
      calc (2 * (m + 1)).choose (m + 1) * (m + 1) * (m.factorial * m.factorial * (m + 1))
          = (2 * (m + 1)).choose (m + 1) * (m + 1).factorial * (m + 1).factorial := by
            rw [hm1]; ring
        _ = (2 * (m + 1)).factorial := hfac
        _ = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := hstep
        _ = (2 * m + 2) * (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by
            rw [hfac0]
        _ = 2 * (2 * m + 1) * (2 * m).choose m * (m.factorial * m.factorial * (m + 1)) := by ring
    have hrecR : ((2 * (m + 1)).choose (m + 1) : ℝ) * ((m : ℝ) + 1) =
        2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
      exact_mod_cast hrec
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsq1 : ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 =
        4 * (2 * (m : ℝ) + 1) ^ 2 * ((2 * m).choose m : ℝ) ^ 2 := by
      calc _ = (((2 * (m + 1)).choose (m + 1) : ℝ) * ((m : ℝ) + 1)) ^ 2 := by ring
        _ = (2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) ^ 2 := by rw [hrecR]
        _ = _ := by ring
    have hkey : (2 * (m : ℝ) + 1) * (2 * ((m : ℝ) + 1) + 1) ≤ 4 * ((m : ℝ) + 1) ^ 2 := by
      nlinarith
    have h1 : ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 * (2 * ((m : ℝ) + 1) + 1) * ((m : ℝ) + 1) ^ 2 ≤
        (4 : ℝ) ^ (2 * (m + 1)) * ((m : ℝ) + 1) ^ 2 := by
      calc ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 * (2 * ((m : ℝ) + 1) + 1) * ((m : ℝ) + 1) ^ 2
          = (((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) * (2 * ((m : ℝ) + 1) + 1) := by ring
        _ = 4 * ((2 * (m : ℝ) + 1) * (2 * ((m : ℝ) + 1) + 1)) *
            (((2 * m).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) := by rw [hsq1]; ring
        _ ≤ 4 * (4 * ((m : ℝ) + 1) ^ 2) * (4 : ℝ) ^ (2 * m) := by
            apply mul_le_mul _ ih (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hkey (by norm_num)
        _ = (4 : ℝ) ^ (2 * (m + 1)) * ((m : ℝ) + 1) ^ 2 := by
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num; ring
    have := le_of_mul_le_mul_right h1 (pow_pos hm1pos 2)
    simpa [Nat.cast_add, Nat.cast_one] using this

private lemma finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * (∑ j ∈ s, b j ^ 2) - 2 * (a i * b i) * (∑ j ∈ s, a j * b j) +
        b i ^ 2 * (∑ j ∈ s, a j ^ 2) := by
      intro i _
      have : ∀ j ∈ s, (a i * b j - a j * b i) ^ 2 =
          a i ^ 2 * b j ^ 2 - 2 * (a i * b i) * (a j * b j) + b i ^ 2 * a j ^ 2 := by
        intro j _; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma I0Trunc_le_exp_div_sqrt (N : ℕ) {s : ℝ} (hs : 0 < s) :
    I0Trunc N s ≤ Real.exp s / Real.sqrt s := by
  -- Term bound: (s/2)^(2m) / (m!)^2 = (choose (2m) m / 4^m) * s^(2m) / (2m)!
  --   ≤ (1 / sqrt (2m + 1)) * s^(2m) / (2m)!
  --   = sqrt (s^(2m) / (2m + 1)!) * sqrt (s^(2m) / (2m)!)
  have h1 : I0Trunc N s ≤
      ∑ m ∈ Finset.range (N + 1),
        Real.sqrt (s ^ (2 * m) / ((2 * m + 1).factorial : ℝ)) *
        Real.sqrt (s ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
    apply Finset.sum_le_sum
    intro m _
    have hfac : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) ^ 2 = ((2 * m).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      have heq : 2 * m - m = m := by omega
      rw [heq] at h
      have hR : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) =
          ((2 * m).factorial : ℝ) := by exact_mod_cast h
      linarith [show ((2 * m).choose m : ℝ) * (m.factorial : ℝ) ^ 2 =
        ((2 * m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) by ring]
    have hcb : ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m ≤ 1 / Real.sqrt (2 * (m : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity)), one_mul]
      have hsq : (((2 * m).choose m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1)) ^ 2 ≤ ((4 : ℝ) ^ m) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2]
        exact centralBinom_bound m
      exact le_of_sq_le_sq hsq (by positivity)
    have hrew : (s / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2) =
        (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) * (s ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
      have h4 : (s / 2) ^ (2 * m) = s ^ (2 * m) / (4 : ℝ) ^ m := by
        rw [div_pow, show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by rw [pow_mul]; norm_num]
      rw [h4, ← hfac]
      have hmpos : (0 : ℝ) < (m.factorial : ℝ) ^ 2 := by positivity
      have hcbpos : (0 : ℝ) < ((2 * m).choose m : ℝ) := by
        exact_mod_cast Nat.choose_pos (show m ≤ 2 * m by omega)
      field_simp
    rw [hrew]
    have hrhs : Real.sqrt (s ^ (2 * m) / ((2 * m + 1).factorial : ℝ)) *
        Real.sqrt (s ^ (2 * m) / ((2 * m).factorial : ℝ)) =
        (1 / Real.sqrt (2 * (m : ℝ) + 1)) * (s ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
      have hfac1 : ((2 * m + 1).factorial : ℝ) = (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac1, ← Real.sqrt_mul (by positivity)]
      have hsq : s ^ (2 * m) / ((2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ)) *
          (s ^ (2 * m) / ((2 * m).factorial : ℝ)) =
          (s ^ (2 * m) / ((2 * m).factorial : ℝ)) ^ 2 * (1 / (2 * (m : ℝ) + 1)) := by
        field_simp
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_div zero_le_one, Real.sqrt_one]
      ring
    rw [hrhs]
    exact mul_le_mul_of_nonneg_right hcb (by positivity)
  have hcs := finset_cauchy_schwarz (Finset.range (N + 1))
    (fun m => Real.sqrt (s ^ (2 * m) / ((2 * m + 1).factorial : ℝ)))
    (fun m => Real.sqrt (s ^ (2 * m) / ((2 * m).factorial : ℝ)))
  have hsum_odd : ∑ m ∈ Finset.range (N + 1),
      (Real.sqrt (s ^ (2 * m) / ((2 * m + 1).factorial : ℝ))) ^ 2 ≤ Real.exp s / s := by
    have hsimp : ∀ m ∈ Finset.range (N + 1),
        (Real.sqrt (s ^ (2 * m) / ((2 * m + 1).factorial : ℝ))) ^ 2 =
        (s ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) / s := by
      intro m _
      rw [Real.sq_sqrt (by positivity), pow_succ]
      field_simp
    rw [Finset.sum_congr rfl hsimp, ← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hs.le
    have hsub : (Finset.range (N + 1)).image (fun m => 2 * m + 1) ⊆ Finset.range (2 * N + 2) := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_range] at hm ⊢; omega
    calc ∑ m ∈ Finset.range (N + 1), s ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)
        = ∑ r ∈ (Finset.range (N + 1)).image (fun m => 2 * m + 1), s ^ r / (r.factorial : ℝ) :=
          (Finset.sum_image (f := fun r : ℕ => s ^ r / (r.factorial : ℝ))
            (g := fun m => 2 * m + 1) (fun a _ b _ h => by dsimp only at h; omega)).symm
      _ ≤ ∑ r ∈ Finset.range (2 * N + 2), s ^ r / (r.factorial : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Real.exp s := Real.sum_le_exp_of_nonneg hs.le (2 * N + 2)
  have hsum_even : ∑ m ∈ Finset.range (N + 1),
      (Real.sqrt (s ^ (2 * m) / ((2 * m).factorial : ℝ))) ^ 2 ≤ Real.exp s := by
    have hsimp : ∀ m ∈ Finset.range (N + 1),
        (Real.sqrt (s ^ (2 * m) / ((2 * m).factorial : ℝ))) ^ 2 =
        s ^ (2 * m) / ((2 * m).factorial : ℝ) := by
      intro m _; rw [Real.sq_sqrt (by positivity)]
    rw [Finset.sum_congr rfl hsimp]
    have hsub : (Finset.range (N + 1)).image (fun m => 2 * m) ⊆ Finset.range (2 * N + 1) := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_range] at hm ⊢; omega
    calc ∑ m ∈ Finset.range (N + 1), s ^ (2 * m) / ((2 * m).factorial : ℝ)
        = ∑ r ∈ (Finset.range (N + 1)).image (fun m => 2 * m), s ^ r / (r.factorial : ℝ) :=
          (Finset.sum_image (f := fun r : ℕ => s ^ r / (r.factorial : ℝ))
            (g := fun m => 2 * m) (fun a _ b _ h => by dsimp only at h; omega)).symm
      _ ≤ ∑ r ∈ Finset.range (2 * N + 1), s ^ r / (r.factorial : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Real.exp s := Real.sum_le_exp_of_nonneg hs.le (2 * N + 1)
  have hsq : (I0Trunc N s) ^ 2 ≤ (Real.exp s / Real.sqrt s) ^ 2 := by
    calc (I0Trunc N s) ^ 2
        ≤ (∑ m ∈ Finset.range (N + 1),
            Real.sqrt (s ^ (2 * m) / ((2 * m + 1).factorial : ℝ)) *
            Real.sqrt (s ^ (2 * m) / ((2 * m).factorial : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (I0Trunc_nonneg N s) h1 2
      _ ≤ (∑ m ∈ Finset.range (N + 1),
            (Real.sqrt (s ^ (2 * m) / ((2 * m + 1).factorial : ℝ))) ^ 2) *
          (∑ m ∈ Finset.range (N + 1),
            (Real.sqrt (s ^ (2 * m) / ((2 * m).factorial : ℝ))) ^ 2) := hcs
      _ ≤ (Real.exp s / s) * Real.exp s :=
          mul_le_mul hsum_odd hsum_even (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
      _ = (Real.exp s / Real.sqrt s) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hs.le]; ring
  exact le_of_sq_le_sq hsq (by positivity)

-- Elementary Gamma integral: ∫_{t > 0} t^m * exp(-c*t) dt = m! / c^(m + 1)
private lemma gamma_integral (m : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-c * t)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-c * t) = (m.factorial : ℝ) / c ^ (m + 1) := by
  let g : ℝ → ℝ := fun t =>
    - (∑ j ∈ Finset.range (m + 1), (m.factorial : ℝ) / (j.factorial : ℝ) * t ^ j / c ^ (m + 1 - j)) *
      Real.exp (-c * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (t ^ m * Real.exp (-c * t)) t := by
    intro t _
    let P : ℝ → ℝ := fun x =>
      ∑ j ∈ Finset.range (m + 1), (m.factorial : ℝ) / (j.factorial : ℝ) * x ^ j / c ^ (m + 1 - j)
    let P' : ℝ → ℝ := fun x =>
      ∑ j ∈ Finset.range (m + 1),
        (m.factorial : ℝ) / (j.factorial : ℝ) * ((j : ℝ) * x ^ (j - 1)) / c ^ (m + 1 - j)
    have hP : HasDerivAt P (P' t) t := by
      have hterm : ∀ j ∈ Finset.range (m + 1),
          HasDerivAt (fun x : ℝ => (m.factorial : ℝ) / (j.factorial : ℝ) * x ^ j / c ^ (m + 1 - j))
            ((m.factorial : ℝ) / (j.factorial : ℝ) * ((j : ℝ) * t ^ (j - 1)) / c ^ (m + 1 - j)) t := by
        intro j _
        exact (((hasDerivAt_pow j t).const_mul _).div_const _)
      exact HasDerivAt.fun_sum hterm
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) ((-c) * Real.exp (-c * t)) t := by
      have h1 : HasDerivAt (fun x : ℝ => -c * x) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      simpa [mul_comm] using h1.exp
    have hprod := hP.fun_neg.fun_mul hexp
    have halg : -P' t * Real.exp (-c * t) + -P t * (-c * Real.exp (-c * t)) =
        t ^ m * Real.exp (-c * t) := by
      have hcancel : c * P t - P' t = t ^ m := by
        have hP'0 : P' t = ∑ j ∈ Finset.range m,
            (m.factorial : ℝ) / (j.factorial : ℝ) * t ^ j / c ^ (m - j) := by
          simp only [P', Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : j < m := Finset.mem_range.mp hj
          have hsub : m + 1 - (j + 1) = m - j := by omega
          have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [hsub, hfac, Nat.add_sub_cancel]
          have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          have hfpos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
          push_cast; field_simp
        have hcP : c * P t = (∑ j ∈ Finset.range m,
            (m.factorial : ℝ) / (j.factorial : ℝ) * t ^ j / c ^ (m - j)) + t ^ m := by
          simp only [P, Finset.sum_range_succ, mul_add, Finset.mul_sum]
          congr 1
          · apply Finset.sum_congr rfl
            intro j hj
            have hj' : j < m := Finset.mem_range.mp hj
            have hpow : c ^ (m + 1 - j) = c * c ^ (m - j) := by
              rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ']
            rw [hpow]; field_simp
          · simp only [Nat.add_sub_cancel_left, pow_one]
            have hmpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
            field_simp
        linarith
      calc -P' t * Real.exp (-c * t) + -P t * (-c * Real.exp (-c * t))
          = (c * P t - P' t) * Real.exp (-c * t) := by ring
        _ = t ^ m * Real.exp (-c * t) := by rw [hcancel]
    rw [halg] at hprod
    exact hprod
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t ^ m * Real.exp (-c * t) :=
    fun t ht => mul_nonneg (pow_nonneg (le_of_lt ht) m) (Real.exp_pos _).le
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : ∀ j ∈ Finset.range (m + 1),
        Tendsto (fun t : ℝ =>
          ((m.factorial : ℝ) / (j.factorial : ℝ) / c ^ (m + 1 - j)) *
            (t ^ j * Real.exp (-c * t))) atTop (𝓝 0) := by
      intro j _
      have hpow : Tendsto (fun t : ℝ => (c * t) ^ j * Real.exp (-(c * t))) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
          (Filter.tendsto_id.const_mul_atTop hc)
      have hscaled : Tendsto (fun t : ℝ => t ^ j * Real.exp (-c * t)) atTop (𝓝 0) := by
        have h2 := hpow.const_mul (c ^ j)⁻¹
        rw [mul_zero] at h2
        refine h2.congr (fun t => ?_)
        rw [mul_pow, neg_mul]
        have : (c ^ j)⁻¹ * (c ^ j * t ^ j * Real.exp (-(c * t))) = t ^ j * Real.exp (-(c * t)) := by
          field_simp
        exact this
      simpa using hscaled.const_mul ((m.factorial : ℝ) / (j.factorial : ℝ) / c ^ (m + 1 - j))
    have hsum : Tendsto (fun t : ℝ =>
        ∑ j ∈ Finset.range (m + 1),
          ((m.factorial : ℝ) / (j.factorial : ℝ) / c ^ (m + 1 - j)) *
            (t ^ j * Real.exp (-c * t))) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum _ h1
    have hsum_neg : Tendsto (fun t : ℝ =>
        -∑ j ∈ Finset.range (m + 1),
          ((m.factorial : ℝ) / (j.factorial : ℝ) / c ^ (m + 1 - j)) *
            (t ^ j * Real.exp (-c * t))) atTop (𝓝 0) := by
      simpa using hsum.neg
    refine hsum_neg.congr (fun t => ?_)
    simp only [g, neg_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _; ring
  have hg0 : g 0 = - ((m.factorial : ℝ) / c ^ (m + 1)) := by
    simp only [g, mul_zero, Real.exp_zero, mul_one, neg_inj]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [zero_pow hj]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ m))).elim
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend, hg0]
  ring

private lemma inv_pow_integral {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 2 ≤ p) :
    IntegrableOn (fun t : ℝ => t⁻¹ ^ p) (Ioi a) ∧
    ∫ t in Ioi a, t⁻¹ ^ p = a⁻¹ ^ (p - 1) / ((p : ℝ) - 1) := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  let g : ℝ → ℝ := fun t => - (t⁻¹ ^ (p - 1)) / ((p : ℝ) - 1)
  have hderiv : ∀ t ∈ Ici a, HasDerivAt g (t⁻¹ ^ p) t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht).ne'
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
    have hpow := (hinv.pow (p - 1)).fun_neg.div_const ((p : ℝ) - 1)
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have halg : -(((p - 1 : ℕ) : ℝ) * t⁻¹ ^ (p - 1 - 1) * -(t ^ 2)⁻¹) / ((p : ℝ) - 1) = t⁻¹ ^ p := by
      rw [hcast]
      have h1 : p - 1 - 1 + 2 = p := by omega
      have h2 : t⁻¹ ^ (p - 1 - 1) * (t ^ 2)⁻¹ = t⁻¹ ^ p := by
        rw [inv_pow, inv_pow, ← mul_inv, ← pow_add, h1]
      calc -(((p : ℝ) - 1) * t⁻¹ ^ (p - 1 - 1) * -(t ^ 2)⁻¹) / ((p : ℝ) - 1)
          = ((p : ℝ) - 1) / ((p : ℝ) - 1) * (t⁻¹ ^ (p - 1 - 1) * (t ^ 2)⁻¹) := by ring
        _ = 1 * t⁻¹ ^ p := by rw [div_self hp1.ne', h2]
        _ = t⁻¹ ^ p := one_mul _
    rw [halg] at hpow
    exact hpow
  have hnonneg : ∀ t ∈ Ioi a, 0 ≤ t⁻¹ ^ p :=
    fun t ht => pow_nonneg (inv_nonneg.mpr (le_of_lt (lt_trans ha ht))) p
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun t : ℝ => t⁻¹ ^ (p - 1)) atTop (𝓝 (0 ^ (p - 1))) := h1.pow (p - 1)
    rw [zero_pow (by omega)] at h2
    simpa [g] using h2.neg.div_const ((p : ℝ) - 1)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
  simp only [g, zero_sub]
  ring

private lemma exp_taylor_3 {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 * Real.exp u := by
  let f0 : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 + t ^ 3 / 6 * Real.exp u - Real.exp t
  let f1 : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 * Real.exp u - Real.exp t
  let f2 : ℝ → ℝ := fun t => 1 + t * Real.exp u - Real.exp t
  have hf2_mono : MonotoneOn f2 (Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact ((continuous_const.add (continuous_id.mul continuous_const)).sub Real.continuous_exp).continuousOn
    · intro x _
      exact (((hasDerivAt_id x).mul_const (Real.exp u)).const_add 1 |>.sub (Real.hasDerivAt_exp x)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt f2 (Real.exp u - Real.exp x) x := by
        simpa [f2] using (((hasDerivAt_id x).mul_const (Real.exp u)).const_add 1).fun_sub (Real.hasDerivAt_exp x)
      rw [hd.deriv]
      linarith [Real.exp_le_exp.mpr hx.2.le]
  have hf2_nn : ∀ x ∈ Icc 0 u, 0 ≤ f2 x := fun x hx => by
    have h0 : f2 0 = 0 := by simp [f2]
    rw [← h0]; exact hf2_mono ⟨le_refl 0, hu⟩ hx hx.1
  have hf1_mono : MonotoneOn f1 (Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact (((continuous_const.add continuous_id).add ((continuous_pow 2).div_const 2 |>.mul continuous_const)).sub Real.continuous_exp).continuousOn
    · intro x _
      have hd : HasDerivAt f1 (f2 x) x := by
        have h1 : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2 * Real.exp u) (1 + x * Real.exp u) x := by
          have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
          have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2 * Real.exp u) (x * Real.exp u) x := by
            have h := ((hasDerivAt_pow 2 x).div_const 2).mul_const (Real.exp u)
            have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 * Real.exp u = x * Real.exp u := by
              simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
            rwa [heq] at h
          exact ha.add hb
        exact h1.fun_sub (Real.hasDerivAt_exp x)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt f1 (f2 x) x := by
        have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
        have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2 * Real.exp u) (x * Real.exp u) x := by
          have h := ((hasDerivAt_pow 2 x).div_const 2).mul_const (Real.exp u)
          have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 * Real.exp u = x * Real.exp u := by
            simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
          rwa [heq] at h
        exact (ha.add hb).fun_sub (Real.hasDerivAt_exp x)
      rw [hd.deriv]
      exact hf2_nn x ⟨hx.1.le, hx.2.le⟩
  have hf1_nn : ∀ x ∈ Icc 0 u, 0 ≤ f1 x := fun x hx => by
    have h0 : f1 0 = 0 := by simp [f1]
    rw [← h0]; exact hf1_mono ⟨le_refl 0, hu⟩ hx hx.1
  have hf0_mono : MonotoneOn f0 (Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact ((((continuous_const.add continuous_id).add ((continuous_pow 2).div_const 2)).add
        (((continuous_pow 3).div_const 6).mul continuous_const)).sub Real.continuous_exp).continuousOn
    · intro x _
      have hd : HasDerivAt f0 (f1 x) x := by
        have ha : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2) (1 + x) x := by
          have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
          have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
            have h := (hasDerivAt_pow 2 x).div_const 2
            have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x := by
              simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
            rwa [heq] at h
          exact h1.add h2
        have hb : HasDerivAt (fun t : ℝ => t ^ 3 / 6 * Real.exp u) (x ^ 2 / 2 * Real.exp u) x := by
          have h := ((hasDerivAt_pow 3 x).div_const 6).mul_const (Real.exp u)
          have heq : ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 * Real.exp u = x ^ 2 / 2 * Real.exp u := by
            simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
          rwa [heq] at h
        exact (ha.add hb).fun_sub (Real.hasDerivAt_exp x)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt f0 (f1 x) x := by
        have ha : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2) (1 + x) x := by
          have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
          have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
            have h := (hasDerivAt_pow 2 x).div_const 2
            have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x := by
              simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
            rwa [heq] at h
          exact h1.add h2
        have hb : HasDerivAt (fun t : ℝ => t ^ 3 / 6 * Real.exp u) (x ^ 2 / 2 * Real.exp u) x := by
          have h := ((hasDerivAt_pow 3 x).div_const 6).mul_const (Real.exp u)
          have heq : ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 * Real.exp u = x ^ 2 / 2 * Real.exp u := by
            simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
          rwa [heq] at h
        exact (ha.add hb).fun_sub (Real.hasDerivAt_exp x)
      rw [hd.deriv]
      exact hf1_nn x ⟨hx.1.le, hx.2.le⟩
  have h0 : f0 0 = 0 := by simp [f0]
  have hu_nn : 0 ≤ f0 u := by
    rw [← h0]; exact hf0_mono ⟨le_refl 0, hu⟩ ⟨hu, le_refl u⟩ hu
  simp only [f0] at hu_nn
  linarith

private lemma srw_green_bound {k : ℕ} (hk : 20 ≤ k) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((closedWalks n k).card : ℝ) * (1 / (2 * (k : ℝ))) ^ n ≤
      1 + 1 / (2 * (k : ℝ)) + 3 / (4 * (k : ℝ) ^ 2) + 300 / (k : ℝ) ^ 3 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk20 : (20 : ℝ) ≤ k := by exact_mod_cast hk
  -- Drop odd terms and keep even terms n = 2m with m ≤ N
  have hodd_drop : ∑ n ∈ Finset.range (N + 1), ((closedWalks n k).card : ℝ) * (1 / (2 * (k : ℝ))) ^ n ≤
      ∑ m ∈ Finset.range (N + 1), ((closedWalks (2 * m) k).card : ℝ) * (1 / (2 * (k : ℝ))) ^ (2 * m) := by
    have hsub : (Finset.range (N + 1)).filter Even ⊆ (Finset.range (N + 1)).image (fun m => 2 * m) := by
      intro x hx
      obtain ⟨hx1, m, rfl⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by simp at hx1; omega), by omega⟩
    have hzero : ∀ n ∈ Finset.range (N + 1), ¬ Even n →
        ((closedWalks n k).card : ℝ) * (1 / (2 * (k : ℝ))) ^ n = 0 := by
      intro n _ hne
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hne
      rw [card_closedWalks_odd m k, Nat.cast_zero, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) Even]
    have h2 : ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Even n),
        ((closedWalks n k).card : ℝ) * (1 / (2 * (k : ℝ))) ^ n = 0 :=
      Finset.sum_eq_zero (fun n hn => hzero n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2)
    rw [h2, add_zero]
    calc ∑ n ∈ (Finset.range (N + 1)).filter Even,
            ((closedWalks n k).card : ℝ) * (1 / (2 * (k : ℝ))) ^ n
        ≤ ∑ n ∈ (Finset.range (N + 1)).image (fun m => 2 * m),
            ((closedWalks n k).card : ℝ) * (1 / (2 * (k : ℝ))) ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ m ∈ Finset.range (N + 1),
            ((closedWalks (2 * m) k).card : ℝ) * (1 / (2 * (k : ℝ))) ^ (2 * m) :=
          Finset.sum_image (fun a _ b _ h => by omega)
  refine hodd_drop.trans ?_
  -- Express finite sum as ∫_{t > 0} e^{-t} * F(t) dt
  let F : ℝ → ℝ := fun t =>
    ∑ m ∈ Finset.range (N + 1),
      ((closedWalks (2 * m) k).card : ℝ) / ((2 * m).factorial : ℝ) * (t / (2 * (k : ℝ))) ^ (2 * m)
  have hterm_int : ∀ m ∈ Finset.range (N + 1),
      IntegrableOn (fun t : ℝ =>
        Real.exp (-t) * (((closedWalks (2 * m) k).card : ℝ) / ((2 * m).factorial : ℝ) *
          (t / (2 * (k : ℝ))) ^ (2 * m))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (((closedWalks (2 * m) k).card : ℝ) / ((2 * m).factorial : ℝ) *
          (t / (2 * (k : ℝ))) ^ (2 * m)) =
        ((closedWalks (2 * m) k).card : ℝ) * (1 / (2 * (k : ℝ))) ^ (2 * m) := by
    intro m _
    have hgam := gamma_integral (2 * m) (c := 1) zero_lt_one
    have hrew : (fun t : ℝ => Real.exp (-t) * (((closedWalks (2 * m) k).card : ℝ) / ((2 * m).factorial : ℝ) *
        (t / (2 * (k : ℝ))) ^ (2 * m))) =
        fun t : ℝ => (((closedWalks (2 * m) k).card : ℝ) / ((2 * m).factorial : ℝ) * (1 / (2 * (k : ℝ))) ^ (2 * m)) *
          (t ^ (2 * m) * Real.exp (-1 * t)) := by
      ext t
      rw [div_pow, one_div, inv_pow, neg_one_mul]
      ring
    rw [hrew]
    refine ⟨hgam.1.const_mul _, ?_⟩
    rw [integral_const_mul, hgam.2, one_pow, div_one]
    have hfac_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) := by positivity
    field_simp
  have hsum_eq : ∑ m ∈ Finset.range (N + 1),
      ((closedWalks (2 * m) k).card : ℝ) * (1 / (2 * (k : ℝ))) ^ (2 * m) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * F t := by
    have h1 : (fun t : ℝ => Real.exp (-t) * F t) =
        fun t : ℝ => ∑ m ∈ Finset.range (N + 1),
          Real.exp (-t) * (((closedWalks (2 * m) k).card : ℝ) / ((2 * m).factorial : ℝ) *
            (t / (2 * (k : ℝ))) ^ (2 * m)) := by
      ext t; simp [F, Finset.mul_sum]
    rw [h1, integral_finsetSum _ (fun m hm => (hterm_int m hm).1)]
    exact Finset.sum_congr rfl (fun m hm => (hterm_int m hm).2.symm)
  rw [hsum_eq]
  -- Split Ioi 0 into Ioc 0 (2 * k) and Ioi (2 * k)
  let a : ℝ := 2 * (k : ℝ)
  have ha_pos : 0 < a := by positivity
  have hF_int : IntegrableOn (fun t : ℝ => Real.exp (-t) * F t) (Ioi 0) := by
    have h1 : (fun t : ℝ => Real.exp (-t) * F t) =
        fun t : ℝ => ∑ m ∈ Finset.range (N + 1),
          Real.exp (-t) * (((closedWalks (2 * m) k).card : ℝ) / ((2 * m).factorial : ℝ) *
            (t / (2 * (k : ℝ))) ^ (2 * m)) := by
      ext t; simp [F, Finset.mul_sum]
    rw [h1]
    exact integrable_finsetSum _ (fun m hm => (hterm_int m hm).1)
  have hsplit_set : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := (Set.Ioc_union_Ioi_eq_Ioi ha_pos.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) := Set.Ioc_disjoint_Ioi_same
  rw [hsplit_set, setIntegral_union hdisj measurableSet_Ioi
    (hF_int.mono_set Set.Ioc_subset_Ioi_self)
    (hF_int.mono_set (Set.Ioi_subset_Ioi ha_pos.le))]
  -- Part A: integral over Ioc 0 (2 * k) bounded by 1 + 1/(2k) + 3/(4k^2) + 240/k^3
  let domA : ℝ → ℝ := fun t =>
    Real.exp (-t) + (1 / (4 * (k : ℝ))) * (t ^ 2 * Real.exp (-t)) +
    (1 / (32 * (k : ℝ) ^ 2)) * (t ^ 4 * Real.exp (-t)) +
    (1 / (384 * (k : ℝ) ^ 3)) * (t ^ 6 * Real.exp (-(1 / 2) * t))
  have hdomA_int : IntegrableOn domA (Ioi 0) := by
    have g0 := (gamma_integral 0 (c := 1) zero_lt_one).1
    have g2 := (gamma_integral 2 (c := 1) zero_lt_one).1
    have g4 := (gamma_integral 4 (c := 1) zero_lt_one).1
    have g6 := (gamma_integral 6 (c := 1 / 2) (by norm_num)).1
    have h0 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
      simpa using g0
    have h2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) (Ioi 0) := by
      simpa using g2
    have h4 : IntegrableOn (fun t : ℝ => t ^ 4 * Real.exp (-t)) (Ioi 0) := by
      simpa using g4
    have h6 : IntegrableOn (fun t : ℝ => t ^ 6 * Real.exp (-(1 / 2) * t)) (Ioi 0) := by
      simpa using g6
    exact ((h0.add (h2.const_mul _)).add (h4.const_mul _)).add (h6.const_mul _)
  have hpartA : ∫ t in Ioc (0 : ℝ) a, Real.exp (-t) * F t ≤
      1 + 1 / (2 * (k : ℝ)) + 3 / (4 * (k : ℝ) ^ 2) + 240 / (k : ℝ) ^ 3 := by
    have hpt : ∀ t ∈ Ioc (0 : ℝ) a, Real.exp (-t) * F t ≤ domA t := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      have hta : t ≤ 2 * (k : ℝ) := ht.2
      have h1 : F t ≤ (I0Trunc N (t / (k : ℝ))) ^ k :=
        sum_closedWalks_le_I0Trunc_pow N k ht0 (by omega)
      have h2 : (I0Trunc N (t / (k : ℝ))) ^ k ≤ (Real.exp ((t / (k : ℝ)) ^ 2 / 4)) ^ k :=
        pow_le_pow_left₀ (I0Trunc_nonneg _ _) (I0Trunc_le_exp_sq N (by positivity)) k
      have h3 : (Real.exp ((t / (k : ℝ)) ^ 2 / 4)) ^ k = Real.exp (t ^ 2 / (4 * (k : ℝ))) := by
        rw [← Real.exp_nat_mul]
        congr 1; field_simp
      have hu : 0 ≤ t ^ 2 / (4 * (k : ℝ)) := by positivity
      have htay := exp_taylor_3 hu
      have hu_le : t ^ 2 / (4 * (k : ℝ)) ≤ t / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hexp_le : Real.exp (t ^ 2 / (4 * (k : ℝ))) ≤ Real.exp (t / 2) :=
        Real.exp_le_exp.mpr hu_le
      have h4 : Real.exp (-t) * Real.exp (t ^ 2 / (4 * (k : ℝ))) ≤ domA t := by
        have hmul := mul_le_mul_of_nonneg_left htay (Real.exp_pos (-t)).le
        have hrem : Real.exp (-t) * ((t ^ 2 / (4 * (k : ℝ))) ^ 3 / 6 * Real.exp (t ^ 2 / (4 * (k : ℝ)))) ≤
            (1 / (384 * (k : ℝ) ^ 3)) * (t ^ 6 * Real.exp (-(1 / 2) * t)) := by
          have h5 := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ Real.exp (-t) * ((t ^ 2 / (4 * (k : ℝ))) ^ 3 / 6) by positivity)
          have h6 : Real.exp (-t) * ((t ^ 2 / (4 * (k : ℝ))) ^ 3 / 6) * Real.exp (t / 2) =
              (1 / (384 * (k : ℝ) ^ 3)) * (t ^ 6 * Real.exp (-(1 / 2) * t)) := by
            have he : Real.exp (-t) * Real.exp (t / 2) = Real.exp (-(1 / 2) * t) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (-t) * ((t ^ 2 / (4 * (k : ℝ))) ^ 3 / 6) * Real.exp (t / 2)
                = ((t ^ 2 / (4 * (k : ℝ))) ^ 3 / 6) * (Real.exp (-t) * Real.exp (t / 2)) := by ring
              _ = ((t ^ 2 / (4 * (k : ℝ))) ^ 3 / 6) * Real.exp (-(1 / 2) * t) := by rw [he]
              _ = (1 / (384 * (k : ℝ) ^ 3)) * (t ^ 6 * Real.exp (-(1 / 2) * t)) := by ring
          linarith [show Real.exp (-t) * ((t ^ 2 / (4 * (k : ℝ))) ^ 3 / 6 * Real.exp (t ^ 2 / (4 * (k : ℝ)))) =
            Real.exp (-t) * ((t ^ 2 / (4 * (k : ℝ))) ^ 3 / 6) * Real.exp (t ^ 2 / (4 * (k : ℝ))) by ring]
        have hmain : Real.exp (-t) * (1 + t ^ 2 / (4 * (k : ℝ)) + (t ^ 2 / (4 * (k : ℝ))) ^ 2 / 2) =
            Real.exp (-t) + (1 / (4 * (k : ℝ))) * (t ^ 2 * Real.exp (-t)) +
            (1 / (32 * (k : ℝ) ^ 2)) * (t ^ 4 * Real.exp (-t)) := by ring
        simp only [domA]
        linarith [show Real.exp (-t) * (1 + t ^ 2 / (4 * (k : ℝ)) + (t ^ 2 / (4 * (k : ℝ))) ^ 2 / 2 +
            (t ^ 2 / (4 * (k : ℝ))) ^ 3 / 6 * Real.exp (t ^ 2 / (4 * (k : ℝ)))) =
          Real.exp (-t) * (1 + t ^ 2 / (4 * (k : ℝ)) + (t ^ 2 / (4 * (k : ℝ))) ^ 2 / 2) +
          Real.exp (-t) * ((t ^ 2 / (4 * (k : ℝ))) ^ 3 / 6 * Real.exp (t ^ 2 / (4 * (k : ℝ)))) by ring]
      calc Real.exp (-t) * F t
          ≤ Real.exp (-t) * (I0Trunc N (t / (k : ℝ))) ^ k :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ ≤ Real.exp (-t) * Real.exp (t ^ 2 / (4 * (k : ℝ))) := by
            rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ ≤ domA t := h4
    have hdomA_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ domA t := fun t ht => by
      simp only [domA]
      have : 0 ≤ t := ht.le
      positivity
    calc ∫ t in Ioc (0 : ℝ) a, Real.exp (-t) * F t
        ≤ ∫ t in Ioc (0 : ℝ) a, domA t :=
          setIntegral_mono_on (hF_int.mono_set Set.Ioc_subset_Ioi_self)
            (hdomA_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hpt
      _ ≤ ∫ t in Ioi (0 : ℝ), domA t :=
          setIntegral_mono_set hdomA_int
            (ae_of_all _ (fun t => by
              by_cases ht : 0 < t
              · exact hdomA_nn t ht
              · simp only [domA]
                have h1 : 0 ≤ t ^ 2 := sq_nonneg t
                have h2 : 0 ≤ t ^ 4 := by positivity
                have h3 : 0 ≤ t ^ 6 := by positivity
                positivity))
            (Eventually.of_forall Set.Ioc_subset_Ioi_self)
      _ = 1 + 1 / (2 * (k : ℝ)) + 3 / (4 * (k : ℝ) ^ 2) + 240 / (k : ℝ) ^ 3 := by
          have g0 := gamma_integral 0 (c := 1) zero_lt_one
          have g2 := gamma_integral 2 (c := 1) zero_lt_one
          have g4 := gamma_integral 4 (c := 1) zero_lt_one
          have g6 := gamma_integral 6 (c := 1 / 2) (by norm_num)
          have h0 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by simpa using g0.1
          have h2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) (Ioi 0) := by simpa using g2.1
          have h4 : IntegrableOn (fun t : ℝ => t ^ 4 * Real.exp (-t)) (Ioi 0) := by simpa using g4.1
          have h6 : IntegrableOn (fun t : ℝ => t ^ 6 * Real.exp (-(1 / 2) * t)) (Ioi 0) := by simpa using g6.1
          have i0 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by simpa using g0.2
          have i2 : ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-t) = 2 := by simpa [Nat.factorial] using g2.2
          have i4 : ∫ t in Ioi (0 : ℝ), t ^ 4 * Real.exp (-t) = 24 := by
            have := g4.2; simp only [neg_one_mul, one_pow, div_one] at this
            rw [this]; norm_num [Nat.factorial]
          have i6 : ∫ t in Ioi (0 : ℝ), t ^ 6 * Real.exp (-(1 / 2) * t) = 92160 := by
            have := g6.2; rw [this]; norm_num [Nat.factorial]
          have h02 : IntegrableOn (fun t : ℝ =>
              Real.exp (-t) + (1 / (4 * (k : ℝ))) * (t ^ 2 * Real.exp (-t))) (Ioi 0) :=
            h0.add (h2.const_mul _)
          have h024 : IntegrableOn (fun t : ℝ =>
              Real.exp (-t) + (1 / (4 * (k : ℝ))) * (t ^ 2 * Real.exp (-t)) +
                (1 / (32 * (k : ℝ) ^ 2)) * (t ^ 4 * Real.exp (-t))) (Ioi 0) :=
            h02.add (h4.const_mul _)
          simp only [domA]
          rw [integral_add h024 (h6.const_mul _),
              integral_add h02 (h4.const_mul _),
              integral_add h0 (h2.const_mul _),
              integral_const_mul, integral_const_mul, integral_const_mul,
              i0, i2, i4, i6]
          field_simp; ring
  -- Part B: integral over Ioi (2 * k) bounded by 60 / k^3
  let p : ℕ := k / 2
  have hp10 : 10 ≤ p := by omega
  have hp_le : 2 * p ≤ k := Nat.mul_div_le k 2
  have hpartB : ∫ t in Ioi a, Real.exp (-t) * F t ≤ 60 / (k : ℝ) ^ 3 := by
    have hinv := inv_pow_integral ha_pos (show 2 ≤ p by omega)
    have hdom_int : IntegrableOn (fun t : ℝ => (k : ℝ) ^ p * t⁻¹ ^ p) (Ioi a) :=
      hinv.1.const_mul _
    have hpt : ∀ t ∈ Ioi a, Real.exp (-t) * F t ≤ (k : ℝ) ^ p * t⁻¹ ^ p := by
      intro t ht
      have ht_gt : 2 * (k : ℝ) < t := ht
      have ht_pos : 0 < t := lt_trans ha_pos ht_gt
      have hs_ge1 : (1 : ℝ) ≤ t / (k : ℝ) := by rw [le_div_iff₀ hkpos]; linarith
      have hs_pos : 0 < t / (k : ℝ) := by positivity
      have h1 : F t ≤ (I0Trunc N (t / (k : ℝ))) ^ k :=
        sum_closedWalks_le_I0Trunc_pow N k ht_pos.le (by omega)
      have h2 : (I0Trunc N (t / (k : ℝ))) ^ k ≤ (Real.exp (t / (k : ℝ)) / Real.sqrt (t / (k : ℝ))) ^ k :=
        pow_le_pow_left₀ (I0Trunc_nonneg _ _) (I0Trunc_le_exp_div_sqrt N hs_pos) k
      have h3 : (Real.exp (t / (k : ℝ)) / Real.sqrt (t / (k : ℝ))) ^ k =
          Real.exp t / (Real.sqrt (t / (k : ℝ))) ^ k := by
        rw [div_pow, ← Real.exp_nat_mul]
        congr 1; field_simp
      have hsqrt_ge1 : 1 ≤ Real.sqrt (t / (k : ℝ)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs_ge1
      have hden : (t / (k : ℝ)) ^ p ≤ (Real.sqrt (t / (k : ℝ))) ^ k := by
        calc (t / (k : ℝ)) ^ p
            = ((Real.sqrt (t / (k : ℝ))) ^ 2) ^ p := by rw [Real.sq_sqrt hs_pos.le]
          _ = (Real.sqrt (t / (k : ℝ))) ^ (2 * p) := by rw [← pow_mul]
          _ ≤ (Real.sqrt (t / (k : ℝ))) ^ k := pow_le_pow_right₀ hsqrt_ge1 hp_le
      calc Real.exp (-t) * F t
          ≤ Real.exp (-t) * (I0Trunc N (t / (k : ℝ))) ^ k :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ ≤ Real.exp (-t) * (Real.exp t / (Real.sqrt (t / (k : ℝ))) ^ k) := by
            rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = 1 / (Real.sqrt (t / (k : ℝ))) ^ k := by
            rw [← mul_div_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ 1 / (t / (k : ℝ)) ^ p :=
            one_div_le_one_div_of_le (pow_pos hs_pos p) hden
        _ = (k : ℝ) ^ p * t⁻¹ ^ p := by
            rw [div_pow, one_div_div, inv_pow, div_eq_mul_inv]
    calc ∫ t in Ioi a, Real.exp (-t) * F t
        ≤ ∫ t in Ioi a, (k : ℝ) ^ p * t⁻¹ ^ p :=
          setIntegral_mono_on (hF_int.mono_set (Set.Ioi_subset_Ioi ha_pos.le))
            hdom_int measurableSet_Ioi hpt
      _ = (k : ℝ) ^ p * (a⁻¹ ^ (p - 1) / ((p : ℝ) - 1)) := by
          rw [integral_const_mul, hinv.2]
      _ = (k : ℝ) / (((p : ℝ) - 1) * (2 : ℝ) ^ (p - 1)) := by
          simp only [a, inv_pow, mul_pow]
          have hk_pow : (k : ℝ) ^ p = (k : ℝ) * (k : ℝ) ^ (p - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [hk_pow]
          field_simp
      _ ≤ 60 / (k : ℝ) ^ 3 := by
          -- Show k^4 ≤ 60 * (p - 1) * 2^(p - 1) for all k ≥ 20 (p = k/2 ≥ 10)!
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
            have hpR : (10 : ℝ) ≤ p := by exact_mod_cast hp10
            linarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          -- Prove for all m ≥ 10: (2 * m + 1)^4 ≤ 60 * (m - 1) * 2^(m - 1) by induction!
          have hpow_nat : ∀ m : ℕ, 10 ≤ m → (2 * m + 1) ^ 4 ≤ 60 * (m - 1) * 2 ^ (m - 1) := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => decide
            | succ m hm ih =>
              have hstep : (2 * (m + 1) + 1) ^ 4 ≤ 2 * (2 * m + 1) ^ 4 := by
                have h1 : (2 * (m + 1) + 1) ^ 4 = 16 * m ^ 4 + 96 * m ^ 3 + 216 * m ^ 2 + 216 * m + 81 := by ring
                have h2 : 2 * (2 * m + 1) ^ 4 = 32 * m ^ 4 + 64 * m ^ 3 + 48 * m ^ 2 + 16 * m + 2 := by ring
                have hm2 : 10 * m ≤ m ^ 2 := by
                  calc 10 * m ≤ m * m := Nat.mul_le_mul_right m hm
                    _ = m ^ 2 := by ring
                have hm3 : 10 * m ^ 2 ≤ m ^ 3 := by
                  calc 10 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hm
                    _ = m ^ 3 := by ring
                have hm4 : 10 * m ^ 3 ≤ m ^ 4 := by
                  calc 10 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right (m ^ 3) hm
                    _ = m ^ 4 := by ring
                rw [h1, h2]
                omega
              have h2pow : 2 * 2 ^ (m - 1) = 2 ^ m := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]
              calc (2 * (m + 1) + 1) ^ 4
                  ≤ 2 * (2 * m + 1) ^ 4 := hstep
                _ ≤ 2 * (60 * (m - 1) * 2 ^ (m - 1)) := Nat.mul_le_mul_left 2 ih
                _ = 60 * (m - 1) * (2 * 2 ^ (m - 1)) := by ring
                _ = 60 * (m - 1) * 2 ^ m := by rw [h2pow]
                _ ≤ 60 * m * 2 ^ m := by
                    apply Nat.mul_le_mul_right
                    apply Nat.mul_le_mul_left
                    omega
                _ = 60 * ((m + 1) - 1) * 2 ^ ((m + 1) - 1) := by simp
          have hk_le : k ≤ 2 * p + 1 := by omega
          have h4_nat : k ^ 4 ≤ 60 * (p - 1) * 2 ^ (p - 1) :=
            le_trans (Nat.pow_le_pow_left hk_le 4) (hpow_nat p hp10)
          have h4_R : (k : ℝ) ^ 4 ≤ 60 * ((p : ℝ) - 1) * (2 : ℝ) ^ (p - 1) := by
            have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]; simp
            have hR : ((k ^ 4 : ℕ) : ℝ) ≤ ((60 * (p - 1) * 2 ^ (p - 1) : ℕ) : ℝ) := by
              exact_mod_cast h4_nat
            simpa [hcast] using hR
          nlinarith [show (k : ℝ) * (k : ℝ) ^ 3 = (k : ℝ) ^ 4 by ring]
  have h300 : (240 : ℝ) / (k : ℝ) ^ 3 + 60 / (k : ℝ) ^ 3 = 300 / (k : ℝ) ^ 3 := by ring
  linarith

/-! ## Section 6: Combining upper and lower bounds into Kesten's asymptotic -/

private lemma connective_lower_bound {k : ℕ} (hk : 20 ≤ k) :
    2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) - 1000 / (k : ℝ) ^ 2 ≤ C k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast (show 10 ≤ k by omega)
  have h2k1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have h2k2 : (0 : ℝ) < 2 * (k : ℝ) - 2 := by linarith
  -- Bound L_N(z) ≤ Lmax for all N and all 0 ≤ z ≤ 1 / (2 * k - 1)
  set Gmax : ℝ := 1 + 1 / (2 * (k : ℝ)) + 3 / (4 * (k : ℝ) ^ 2) + 300 / (k : ℝ) ^ 3
  set Lmax : ℝ := ((2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1)) * Gmax
  have hLmax_pos : 0 < Lmax := by
    have : 0 < Gmax := by positivity
    positivity
  have hL_bound : ∀ M : ℕ, ∀ z : ℝ, 0 ≤ z → z ≤ 1 / (2 * (k : ℝ) - 1) →
      ∑ ℓ ∈ Finset.range (M + 1), ((nrClosedFinset ℓ k).card : ℝ) * z ^ ℓ ≤ Lmax := by
    intro M z hz0 hzle
    have hmono : ∑ ℓ ∈ Finset.range (M + 1), ((nrClosedFinset ℓ k).card : ℝ) * z ^ ℓ ≤
        ∑ ℓ ∈ Finset.range (M + 1), ((nrClosedFinset ℓ k).card : ℝ) * (1 / (2 * (k : ℝ) - 1)) ^ ℓ :=
      Finset.sum_le_sum (fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hzle ℓ) (Nat.cast_nonneg _))
    refine hmono.trans ?_
    have hbt := backtracking_bound (show 2 ≤ k by omega) Gmax (srw_green_bound hk) M
    have hmul := mul_le_mul_of_nonneg_left hbt (show 0 ≤ (2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1) by positivity)
    have hcancel : (2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1) *
        ((2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 2) *
          ∑ ℓ ∈ Finset.range (M + 1), ((nrClosedFinset ℓ k).card : ℝ) * (1 / (2 * (k : ℝ) - 1)) ^ ℓ) =
        ∑ ℓ ∈ Finset.range (M + 1), ((nrClosedFinset ℓ k).card : ℝ) * (1 / (2 * (k : ℝ) - 1)) ^ ℓ := by
      have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp [h2k1.ne', h2k2.ne', hk1]
    rwa [hcancel] at hmul
  -- First show (2 * k - 1) / Lmax ≤ C k by contradiction via loop_erasure_bound
  have hmain_lb : (2 * (k : ℝ) - 1) / Lmax ≤ C k := by
    by_contra hlt
    push Not at hlt
    set w : ℝ := Lmax / (2 * (k : ℝ) - 1)
    have hw_pos : 0 < w := by positivity
    have hCw : C k * w < 1 := by
      have h1 : C k * Lmax < 2 * (k : ℝ) - 1 := (lt_div_iff₀ hLmax_pos).mp hlt
      simp only [w]
      rw [← mul_div_assoc, div_lt_one h2k1]
      exact h1
    -- Choose r with C k * w < r < 1; then eventually f m k * w ^ m ≤ r ^ m
    set r : ℝ := (C k * w + 1) / 2 with hr_def
    have hr_lt1 : r < 1 := by linarith [hr_def]
    have hr_pos : 0 < r := by
      have hC_nn : 0 ≤ C k :=
        ge_of_tendsto (tendsto_connective (show 1 ≤ k by omega))
          (Eventually.of_forall fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have : 0 ≤ C k * w := mul_nonneg hC_nn hw_pos.le
      linarith [hr_def]
    have hlim := (tendsto_connective (show 1 ≤ k by omega)).mul_const w
    have hlt_r : C k * w < r := by linarith [hr_def]
    have hev : ∀ᶠ m : ℕ in atTop, (f m k : ℝ) ^ (1 / (m : ℝ)) * w < r :=
      hlim.eventually (gt_mem_nhds hlt_r)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M₀, hM₀⟩ := hev
    -- Bound ∑_{m=0}^N f(m,k) * w^m uniformly in N
    let headSum : ℝ := ∑ m ∈ Finset.range (M₀ + 1), (f m k : ℝ) * w ^ m
    let Btot : ℝ := Lmax * (headSum + 1 / (1 - r))
    have hBtot_bound : ∀ N : ℕ, ∀ z : ℝ, 0 < z → z < 1 / (2 * (k : ℝ) - 1) →
        ∑ n ∈ Finset.range (N + 1), ((nrFinset n k).card : ℝ) * z ^ n ≤ Btot := by
      intro N z hz0 hzlt
      have hle := loop_erasure_bound (k := k) N hz0.le
      set LN : ℝ := ∑ ℓ ∈ Finset.range (N + 1), ((nrClosedFinset ℓ k).card : ℝ) * z ^ ℓ
      have hLN_le : LN ≤ Lmax := hL_bound N z hz0.le hzlt.le
      have hLN_nn : 0 ≤ LN := Finset.sum_nonneg (fun _ _ => by positivity)
      have hzL_le : z * LN ≤ w := by
        calc z * LN ≤ (1 / (2 * (k : ℝ) - 1)) * Lmax :=
              mul_le_mul hzlt.le hLN_le hLN_nn (by positivity)
          _ = w := by simp [w]; ring
      have hsum_w : ∑ m ∈ Finset.range (N + 1), (f m k : ℝ) * (z * LN) ^ m ≤
          headSum + 1 / (1 - r) := by
        have h1 : ∑ m ∈ Finset.range (N + 1), (f m k : ℝ) * (z * LN) ^ m ≤
            ∑ m ∈ Finset.range (N + 1), (f m k : ℝ) * w ^ m :=
          Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg hz0.le hLN_nn) hzL_le m) (Nat.cast_nonneg _))
        refine h1.trans ?_
        have hterm_r : ∀ m : ℕ, M₀ + 1 ≤ m → (f m k : ℝ) * w ^ m ≤ r ^ m := by
          intro m hm
          have hm1 : M₀ ≤ m := by omega
          have hm0 : m ≠ 0 := by omega
          have hlt' := hM₀ m hm1
          have hpow := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hw_pos.le)
            hlt'.le m
          rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hm0] at hpow
          exact hpow
        by_cases hNM : N ≤ M₀
        · have hsub : Finset.range (N + 1) ⊆ Finset.range (M₀ + 1) :=
            Finset.range_mono (by omega)
          have h2 : ∑ m ∈ Finset.range (N + 1), (f m k : ℝ) * w ^ m ≤ headSum :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          have h3 : 0 ≤ 1 / (1 - r) := by
            have : 0 < 1 - r := by linarith
            positivity
          linarith
        · have hsplit : ∑ m ∈ Finset.range (N + 1), (f m k : ℝ) * w ^ m =
              headSum + ∑ m ∈ Finset.Ico (M₀ + 1) (N + 1), (f m k : ℝ) * w ^ m := by
            symm
            exact Finset.sum_range_add_sum_Ico (fun m => (f m k : ℝ) * w ^ m) (by omega)
          rw [hsplit]
          apply add_le_add (le_refl headSum)
          calc ∑ m ∈ Finset.Ico (M₀ + 1) (N + 1), (f m k : ℝ) * w ^ m
              ≤ ∑ m ∈ Finset.Ico (M₀ + 1) (N + 1), r ^ m :=
                Finset.sum_le_sum (fun m hm => hterm_r m (Finset.mem_Ico.mp hm).1)
            _ ≤ ∑ m ∈ Finset.range (N + 1), r ^ m :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun m hm => Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
                  (fun _ _ _ => pow_nonneg hr_pos.le _)
            _ = (1 - r ^ (N + 1)) / (1 - r) := by
                rw [geom_sum_eq hr_lt1.ne]
                have hne : r - 1 ≠ 0 := by linarith
                have hne1 : 1 - r ≠ 0 := by linarith
                field_simp [hne, hne1]; ring
            _ ≤ 1 / (1 - r) := by
                apply div_le_div_of_nonneg_right _ (by linarith)
                linarith [pow_nonneg hr_pos.le (N + 1)]
      calc ∑ n ∈ Finset.range (N + 1), ((nrFinset n k).card : ℝ) * z ^ n
          ≤ LN * ∑ m ∈ Finset.range (N + 1), (f m k : ℝ) * (z * LN) ^ m := hle
        _ ≤ Lmax * (headSum + 1 / (1 - r)) :=
            mul_le_mul hLN_le hsum_w
              (Finset.sum_nonneg (fun m _ => mul_nonneg (Nat.cast_nonneg _)
                (pow_nonneg (mul_nonneg hz0.le hLN_nn) m)))
              hLmax_pos.le
    -- Choose N = 2 * ⌈max Btot 0⌉ + 4 and z = (1 - 1 / (2 * N)) / (2k - 1)
    let N : ℕ := 2 * Nat.ceil (max Btot 0) + 4
    let z : ℝ := (1 - 1 / (2 * (N : ℝ))) / (2 * (k : ℝ) - 1)
    have hN1_nat : 1 ≤ N := by dsimp only [N]; omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1sub_pos : 0 < 1 - 1 / (2 * (N : ℝ)) := by
      have : 1 / (2 * (N : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN1_nat
        linarith
      linarith
    have hz_pos : 0 < z := div_pos h1sub_pos h2k1
    have hz_lt : z < 1 / (2 * (k : ℝ) - 1) := by
      apply div_lt_div_of_pos_right _ h2k1
      have : 0 < 1 / (2 * (N : ℝ)) := by positivity
      linarith
    have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (N : ℝ))) ^ N := by
      have h1 := one_add_mul_le_pow (a := -(1 / (2 * (N : ℝ)))) (by
        have : 1 / (2 * (N : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN1_nat
          linarith
        linarith) N
      have h2 : 1 + (N : ℝ) * -(1 / (2 * (N : ℝ))) = 1 / 2 := by field_simp; ring
      linarith [show (1 + -(1 / (2 * (N : ℝ)))) ^ N = (1 - 1 / (2 * (N : ℝ))) ^ N by ring]
    have hlow : (N : ℝ) / 2 ≤ ∑ n ∈ Finset.range (N + 1), ((nrFinset n k).card : ℝ) * z ^ n := by
      have hsub : (Finset.Icc 1 N) ⊆ Finset.range (N + 1) := by
        intro n hn; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
      have hterm : ∀ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ≤ ((nrFinset n k).card : ℝ) * z ^ n := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        have hcard : ((nrFinset n k).card : ℝ) = 2 * (k : ℝ) * (2 * (k : ℝ) - 1) ^ (n - 1) := by
          have h1 := card_nrFinset (show 1 ≤ k by omega) (n - 1)
          rw [Nat.sub_add_cancel hn1] at h1
          have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hR : ((nrFinset n k).card : ℝ) = ((2 * k * (2 * k - 1) ^ (n - 1) : ℕ) : ℝ) := by
            exact_mod_cast h1
          simpa [hcast] using hR
        rw [hcard]
        have hrew : 2 * (k : ℝ) * (2 * (k : ℝ) - 1) ^ (n - 1) * z ^ n =
            (2 * (k : ℝ) / (2 * (k : ℝ) - 1)) * (1 - 1 / (2 * (N : ℝ))) ^ n := by
          simp only [z, div_pow]
          have hpow : (2 * (k : ℝ) - 1) ^ n = (2 * (k : ℝ) - 1) ^ (n - 1) * (2 * (k : ℝ) - 1) := by
            rw [← pow_succ, Nat.sub_add_cancel hn1]
          rw [hpow]
          field_simp [h2k1.ne']
        rw [hrew]
        have hratio : 1 ≤ 2 * (k : ℝ) / (2 * (k : ℝ) - 1) := by
          rw [one_le_div h2k1]; linarith
        have hpow_ge : (1 - 1 / (2 * (N : ℝ))) ^ N ≤ (1 - 1 / (2 * (N : ℝ))) ^ n :=
          pow_le_pow_of_le_one h1sub_pos.le (by linarith [show 0 < 1 / (2 * (N : ℝ)) by positivity]) hnN
        calc (1 / 2 : ℝ) ≤ 1 * (1 - 1 / (2 * (N : ℝ))) ^ N := by linarith
          _ ≤ (2 * (k : ℝ) / (2 * (k : ℝ) - 1)) * (1 - 1 / (2 * (N : ℝ))) ^ n :=
              mul_le_mul hratio hpow_ge (pow_nonneg h1sub_pos.le N) (by positivity)
      calc (N : ℝ) / 2 = ∑ _n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ((nrFinset n k).card : ℝ) * z ^ n :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ n ∈ Finset.range (N + 1), ((nrFinset n k).card : ℝ) * z ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hBtot_lt : Btot < (N : ℝ) / 2 := by
      have h1 : max Btot 0 ≤ Nat.ceil (max Btot 0) := Nat.le_ceil _
      have h2 : Btot ≤ max Btot 0 := le_max_left _ _
      have h3 : (N : ℝ) = 2 * (Nat.ceil (max Btot 0) : ℝ) + 4 := by
        dsimp only [N]; push_cast; ring
      linarith
    linarith [hBtot_bound N z hz_pos hz_lt]
  -- Algebraic simplification: 2k - 1 - 1/(2k) - 1000/k^2 ≤ (2k - 1) / Lmax for k ≥ 10
  refine le_trans ?_ hmain_lb
  rw [le_div_iff₀ hLmax_pos]
  have hLmax_ub : Lmax ≤ 1 + 1 / (4 * (k : ℝ) ^ 2) + 300 / (k : ℝ) ^ 3 := by
    have hden : (0 : ℝ) < 4 * (k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) := by positivity
    rw [← mul_le_mul_iff_right₀ hden]
    have hL : Lmax * (4 * (k : ℝ) ^ 3 * (2 * (k : ℝ) - 1)) =
        8 * (k : ℝ) ^ 4 - 4 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 + 2394 * (k : ℝ) - 2400 := by
      simp only [Lmax, Gmax]
      have h1 : (2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1) *
          (1 + 1 / (2 * (k : ℝ)) + 3 / (4 * (k : ℝ) ^ 2) + 300 / (k : ℝ) ^ 3) *
          (4 * (k : ℝ) ^ 3 * (2 * (k : ℝ) - 1)) =
          (2 * (k : ℝ) - 2) * ((1 + 1 / (2 * (k : ℝ)) + 3 / (4 * (k : ℝ) ^ 2) + 300 / (k : ℝ) ^ 3) *
            (4 * (k : ℝ) ^ 3)) * ((2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 1)) := by ring
      rw [h1, div_self h2k1.ne', mul_one]
      have h2 : (1 + 1 / (2 * (k : ℝ)) + 3 / (4 * (k : ℝ) ^ 2) + 300 / (k : ℝ) ^ 3) * (4 * (k : ℝ) ^ 3) =
          4 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1200 := by field_simp; ring
      rw [h2]; ring
    have hR : (1 + 1 / (4 * (k : ℝ) ^ 2) + 300 / (k : ℝ) ^ 3) * (4 * (k : ℝ) ^ 3 * (2 * (k : ℝ) - 1)) =
        8 * (k : ℝ) ^ 4 - 4 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2 + 2399 * (k : ℝ) - 1200 := by
      have h3 : (1 + 1 / (4 * (k : ℝ) ^ 2) + 300 / (k : ℝ) ^ 3) * (4 * (k : ℝ) ^ 3) =
          4 * (k : ℝ) ^ 3 + (k : ℝ) + 1200 := by field_simp; ring
      calc (1 + 1 / (4 * (k : ℝ) ^ 2) + 300 / (k : ℝ) ^ 3) * (4 * (k : ℝ) ^ 3 * (2 * (k : ℝ) - 1))
          = ((1 + 1 / (4 * (k : ℝ) ^ 2) + 300 / (k : ℝ) ^ 3) * (4 * (k : ℝ) ^ 3)) * (2 * (k : ℝ) - 1) := by ring
        _ = (4 * (k : ℝ) ^ 3 + (k : ℝ) + 1200) * (2 * (k : ℝ) - 1) := by rw [h3]
        _ = _ := by ring
    linarith
  have hfac_nn : 0 ≤ 2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) - 1000 / (k : ℝ) ^ 2 := by
    have h1 : 1 / (2 * (k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h2 : 1000 / (k : ℝ) ^ 2 ≤ 10 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hprod : (2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) - 1000 / (k : ℝ) ^ 2) *
      (1 + 1 / (4 * (k : ℝ) ^ 2) + 300 / (k : ℝ) ^ 3) ≤ 2 * (k : ℝ) - 1 := by
    have hdiff : (2 * (k : ℝ) - 1) -
        (2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) - 1000 / (k : ℝ) ^ 2) *
          (1 + 1 / (4 * (k : ℝ) ^ 2) + 300 / (k : ℝ) ^ 3) =
        (3202 * (k : ℝ) ^ 3 + 2401 * (k : ℝ) ^ 2 + 3200 * (k : ℝ) + 2400000) /
          (8 * (k : ℝ) ^ 5) := by
      field_simp
      ring
    have hpos : (0 : ℝ) < (3202 * (k : ℝ) ^ 3 + 2401 * (k : ℝ) ^ 2 + 3200 * (k : ℝ) + 2400000) /
        (8 * (k : ℝ) ^ 5) := by
      positivity
    linarith
  exact (mul_le_mul_of_nonneg_left hLmax_ub hfac_nn).trans hprod

end OMA.P_erdos_528_R1_H3

theorem OMA.solution : OMA.R_erdos_528_R1.H3 := by
  rw [OMA.R_erdos_528_R1.H3, Asymptotics.isBigO_iff]
  refine ⟨1000, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 20] with k hk
  have hup := OMA.P_erdos_528_R1_H3.connective_upper_bound (show 2 ≤ k by omega)
  have hlo := OMA.P_erdos_528_R1_H3.connective_lower_bound hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1 / (k : ℝ) ^ 2 by positivity)]
  rw [abs_le]
  have h2le : 2 / (k : ℝ) ^ 2 ≤ 1000 / (k : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hmul : 1000 * (1 / (k : ℝ) ^ 2) = 1000 / (k : ℝ) ^ 2 := by ring
  constructor <;> linarith
