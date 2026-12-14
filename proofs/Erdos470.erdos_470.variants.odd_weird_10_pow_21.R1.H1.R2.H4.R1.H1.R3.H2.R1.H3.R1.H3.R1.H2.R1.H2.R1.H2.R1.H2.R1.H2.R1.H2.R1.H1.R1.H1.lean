import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 2, true), (7, 1, false), (17, 1, false)] 29 7 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (17, 1, false), (29, 1, false)] 31 6 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (17, 1, false)] 33 7 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (17, 1, false), (31, 1, false)] 45 6 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (17, 2, true), (31, 1, false), (43, 1, false)] 49 5 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (17, 2, true), (31, 1, false), (37, 1, false)] 41 5 (10 ^ 21) ∧     closes [(3, 2, true), (7, 1, false), (17, 1, false), (23, 1, false)] 29 6 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, false), (17, 1, false), (23, 1, false)] 31 6 (10 ^ 21) ∧     closes [(3, 3, false), (7, 1, true), (17, 2, true), (23, 1, false), (29, 1, false)] 61 5 (10 ^ 21)) →   closes [(3, 2, false), (7, 1, false), (17, 1, false)] 21 7 (10 ^ 21)

/-
Split at the exact exponent two of 3 and the first prime above 17. The
cutoff hypotheses leave the pairs (23,29), (31,37), (31,41), (31,43).
For any of these pairs (i,m), write n=3213·im·pqrst·k. To express the
excess σ(n)−2n, build a subset sum interval from 24 on the prefix, extend
by the five increasing primes and interpolate by k. For the small k not
handled directly by the interval, decide a short residue mask avoiding
multiples of k. Two Bézout congruences on the prefix through p and q
exclude the three missing even sums 2,6,14. Deficiency of n/t bounds
the excess from above, so complementing the witness contradicts weirdness.
-/

namespace OMA.SeventeenSplit
open Finset

/-- All sums in the interval from 24 to `n - 24` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 24 ≤ z → z + 24 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 47 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 24 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 48 ≤ m) (hp : 0 < p) (hw : 24 * p + 48 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-24) * p) := by
  intro z lo hi
  by_cases hz : z + 24 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-24)/p) (m-24)
  have yl : 24 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 24 := min_le_right _ _
  have ylo : y * p ≤ z - 24 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 24 ≤ n := by
    unfold y
    rcases le_total ((z-24)/p) (m-24) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-24) hp
      omega
    · rw [min_eq_right h]
      omega
  obtain ⟨T, ht, et⟩ := ha (z - y*p) (by omega) yhi
  obtain ⟨U, hu, eu⟩ := hb y yl (by omega)
  refine ⟨T ∪ U.image (· * p), union_subset_union ht (image_mono _ hu), ?_⟩
  rw [sum_union (dis.mono ht (image_mono _ hu)), sum_image, et]
  · rw [← sum_mul, eu]
    omega
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp e

private def possible : List ℕ → ℕ → Bool
  | [], z => z == 0
  | d :: L, z => possible L z || (decide (d ≤ z) && possible L (z-d))

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, beq_iff_eq] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 47 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n k : ℕ} (base : Covers A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true)
    (small : ∀ d ∈ A, d < k) {z : ℕ} (lo : 24 ≤ z) (hi : z + 24 ≤ n + L.sum)
    (lim : z ≤ k+23) : ∃ T ⊆ A ∪ L.toFinset, (∀ d ∈ T, d < k) ∧ ∑ d ∈ T, d = z := by
  induction L generalizing A n with
  | nil =>
    obtain ⟨T,hT,e⟩ := base z lo (by simpa using hi)
    exact ⟨T,hT.trans subset_union_left,fun d hd => small d (hT hd),e⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases h : d < k
    · have step := base.adjoin (dis d (by simp)) ok.1
      have hdis : ∀ a ∈ L, a ∉ insert d A := by
        intro a ha ha'
        rcases mem_insert.mp ha' with rfl | h'
        · exact hd ha
        · exact dis a (List.mem_cons_of_mem _ ha) h'
      have hsm : ∀ a ∈ insert d A, a < k := by
        intro a ha
        rcases mem_insert.mp ha with rfl|h'
        · exact h
        exact small a h'
      simpa using ih step hn hdis ok.2 hsm (by simpa [add_assoc] using hi)
    obtain ⟨T,hT,e⟩ := base z lo (by omega)
    exact ⟨T,hT.trans subset_union_left,fun d hd => small d (hT hd),e⟩

private def Pair (i m : ℕ) : Prop :=
  i = 23 ∧ m = 29 ∨ i = 31 ∧ m = 37 ∨ i = 31 ∧ m = 41 ∨ i = 31 ∧ m = 43

private theorem pair_info {i m : ℕ} (choice : Pair i m) :
    i.Prime ∧ 23 ≤ i ∧ i < m ∧ m.Prime ∧ 29 ≤ m ∧ 1660000 ≤ 2500*i*m := by
  rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

private abbrev M : ℕ := 27*7*17
private def seed : List ℕ := [1,3,7,9,17,21,27]

private theorem seed_cover : Covers seed.toFinset 85 := by
  have cert : (List.range 38).all (fun i => possible seed (i+24)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-24) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

private def rest (i m : ℕ) : List ℕ :=
  [i,m,51,63,3*i,119,3*m,153,
   189,7*i,7*m,9*i,357,9*m,459,17*i,
   17*m,21*i,21*m,27*i,1071,27*m,i*m,51*i,
   51*m,63*i,63*m,3213,119*i,3*i*m,119*m,153*i,
   153*m,189*i,189*m,7*i*m,357*i,9*i*m,357*m,459*i,
   459*m,17*i*m,21*i*m,1071*i,27*i*m,1071*m,51*i*m,63*i*m,
   3213*i,3213*m,119*i*m,153*i*m,189*i*m,357*i*m,459*i*m,1071*i*m]

set_option maxRecDepth 4096 in
private theorem residue_small {i m k w : ℕ} (choice : Pair i m) (kl : 27 < k)
    (lo : 24 ≤ w) (hi : w ≤ k+23) (hu : w+24 ≤ 2500*i*m) :
    ∃ T ⊆ (M*i*m).properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  have ds : ∀ d ∈ seed.toFinset ∪ (rest i m).toFinset, d ∣ M*i*m ∧ d < M*i*m := by
    simp only [mem_union, List.mem_toFinset, ← List.mem_append]
    rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have sm : ∀ d ∈ seed.toFinset, d < k := fun d h =>
    lt_of_le_of_lt ((by decide : ∀ u ∈ seed.toFinset, u ≤ 27) d h) (by omega)
  have length_bound : 2500*i*m ≤ 85 + (rest i m).sum := by
    rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨T,hT,small,e⟩ := extend_list (L := rest i m) seed_cover
    (by rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel)
    (by rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel)
    (by rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel) sm lo (hu.trans length_bound) hi
  refine ⟨T, fun d hd => Nat.mem_properDivisors.mpr (ds d (hT hd)), ?_, e⟩
  intro d hd div
  have pos : 0 < M*i*m := by rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have dp := Nat.pos_of_dvd_of_pos (ds d (hT hd)).1 pos
  exact (Nat.not_le_of_gt (small d hd)) (Nat.le_of_dvd dp div)

private theorem prefix_cover {i m : ℕ} (choice : Pair i m) :
    Covers (M*i*m).properDivisors (2500*i*m) := by
  intro z lo hi
  obtain ⟨T,hT,_,e⟩ := residue_small (k := 2500*i*m) choice (by have := pair_info choice; omega) lo (by omega) (by omega)
  exact ⟨T,hT,e⟩

private theorem scaled_disjoint {A B : Finset ℕ} {a p : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (B.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_prime {a v p : ℕ} (h : Covers a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (hsize : 24*p + 48 ≤ v) : Covers (a*p).properDivisors (v*p) := by
  have dvd : ∀ d ∈ a.properDivisors, d ∣ a := fun _ x => (Nat.mem_properDivisors.mp x).1
  have h' := h.scale h (by omega) hp.pos hsize (scaled_disjoint dvd hp hc)
  intro z lo hi
  refine (h'.mono ?_) z lo ?_
  · intro d hd
    rcases mem_union.mp hd with h | h
    · obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp h
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _, lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p, Nat.mul_lt_mul_of_pos_right lt hp.pos⟩
  · rw [Nat.sub_mul]; omega

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 23 ≤ p) (ha : 0 < a) (hh : a < 23) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 23 ≤ p) : M.Coprime p := by
  change Nat.Coprime (3*3*3*7*17) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by decide) (by decide)

private theorem prefix_coprime {i m w : ℕ} (choice : Pair i m) (hw : w.Prime) (mw : m < w) :
    (M*i*m).Coprime w := by
  obtain ⟨hi,il,im,hm,_,_⟩ := pair_info choice
  exact ((coprime_base hw (by omega)).mul_left ((Nat.coprime_primes hi hw).mpr (by omega))).mul_left
    ((Nat.coprime_primes hm hw).mpr mw.ne)

private theorem blocks {i m p q r s t : ℕ} (hm : m.Prime) (choice : Pair i m)
    (mp : m < p) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 31 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (tl : 47 ≤ t) (tu : t ≤ 231000000) (pu : p < 900) (qu : q ≤ 1970) (ru : r ≤ 7410) :
    Covers (M*i*m*p*q*r*s*t).properDivisors (2*M*i*m*p*q*r*s*17+24) := by
  obtain ⟨hi,il,im,_,ml,lower⟩ := pair_info choice
  have mpos := hm.pos
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  have sl := hs.pos
  have base := prefix_cover choice
  have cop : ∀ w : ℕ, w.Prime → m < w → (M*i*m).Coprime w := fun w hw mw =>
    prefix_coprime choice hw mw
  have h1 := extend_prime base hp (cop p hp mp) (by omega)
  have h1low := Nat.mul_le_mul lower hl
  have h2 := extend_prime h1 hq ((cop q hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)) (by omega)
  have l2 := Nat.mul_le_mul h1low (by omega : 32 ≤ q)
  have h3 := extend_prime h2 hr (((cop r hr (by omega)).mul_left
    ((Nat.coprime_primes hp hr).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hr).mpr qr.ne)) (by omega)
  have l3 := Nat.mul_le_mul l2 (by omega : 31 ≤ r)
  have h4 := extend_prime h3 hs ((((cop s hs (by omega)).mul_left
    ((Nat.coprime_primes hp hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr hs).mpr rs.ne)) (by omega)
  have l4 := Nat.mul_le_mul l3 (by omega : 31 ≤ s)
  have h5 := extend_prime h4 ht (((((cop t ht (by omega)).mul_left
    ((Nat.coprime_primes hp ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hs ht).mpr st.ne)) (by omega)
  have big : 2*M*i*m*17+24 ≤ 2500*i*m*t := by
    rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold M <;> omega
  have low : 0 < p*q*r*s := by positivity
  intro z lo hi
  refine h5 z lo (hi.trans ?_)
  calc
    2*M*i*m*p*q*r*s*17+24 ≤ (2*M*i*m*17+24)*(p*q*r*s) := by nlinarith only [low]
    _ ≤ (2500*i*m*t)*(p*q*r*s) := Nat.mul_le_mul_right _ big
    _ = 2500*i*m*p*q*r*s*t := by ring
private def mask : List ℕ → ℕ
  | [] => 1
  | x :: xs => let a := mask xs; a ||| (a <<< x)

private theorem witness {L : List ℕ} {z : ℕ} (hL : L.Nodup) (hz : (mask L).testBit z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    change (2^1-1 : ℕ).testBit z = true at hz
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hz
    exact ⟨∅, empty_subset _, by rw [sum_empty]; omega⟩
  | cons d L ih =>
    obtain ⟨hd,hl⟩ := List.nodup_cons.mp hL
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hz
    rw [List.toFinset_cons]
    rcases hz with h | ⟨h,hz⟩
    · obtain ⟨T,ht,e⟩ := ih hl h
      exact ⟨T, ht.trans (subset_insert ..), e⟩
    obtain ⟨T,ht,e⟩ := ih hl hz
    exact ⟨insert d T, insert_subset_insert d ht, by
      rw [sum_insert (fun hm => hd (List.mem_toFinset.mp (ht hm))), e]; omega⟩

private def residue_list (i m k : ℕ) :=
  ([1,3,7,9,17,21,27,i,m] : List ℕ).filter fun x => ¬ k ∣ x

set_option maxRecDepth 4096 in
private theorem residue_short {i m k w : ℕ} (choice : Pair i m) (kl : 17 < k) (ku : k ≤ 27)
    (lo : 24 ≤ w) (hi : w ≤ k+23) :
    ∃ T ⊆ (M*i*m).properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  have tab : ∀ v ∈ List.range 28, 17 < v → (residue_list i m v).Nodup ∧
      (∀ x ∈ residue_list i m v, x ∣ M*i*m ∧ x < M*i*m ∧ ¬ v ∣ x) ∧
      ∀ z ∈ List.range 51, 24 ≤ z → z ≤ v+23 → (mask (residue_list i m v)).testBit z = true := by
    rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨nodup,ds,vals⟩ := tab k (List.mem_range.mpr (by omega)) kl
  obtain ⟨T,hT,eT⟩ := witness nodup (vals w (List.mem_range.mpr (by omega)) lo hi)
  refine ⟨T,?_,fun x hx => (ds x (List.mem_toFinset.mp (hT hx))).2.2,eT⟩
  intro x hx
  obtain ⟨dv,lt,_⟩ := ds x (List.mem_toFinset.mp (hT hx))
  exact Nat.mem_properDivisors.mpr ⟨dv,lt⟩

private theorem residue {i m p q k w a : ℕ} (choice : Pair i m) (mp : m < p)
    (pp : p.Prime) (hq : q.Prime) (hl : 37 ≤ p) (pq : p < q) (qu : q ≤ 7410)
    (dp : M*i*m*p ∣ a) (dq : M*i*m*q ∣ a) (ap : 0 < a)
    (ku : k ≤ 4910000) (kl : 17 < k) (lo : 24 ≤ w) (hi : w ≤ k+23) :
    ∃ T ⊆ a.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  have sub : ∀ v : ℕ, v ∣ a → v.properDivisors ⊆ a.properDivisors := by
    intro v hv d hd
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dv.trans hv,lt.trans_le (Nat.le_of_dvd ap hv)⟩

  have lower := (pair_info choice).2.2.2.2.2
  by_cases small : k ≤ 27
  · obtain ⟨T,hT,avoid,eq⟩ := residue_short choice kl small lo hi
    exact ⟨T,hT.trans (sub _ ((dvd_mul_right ..).trans dp)),avoid,eq⟩
  have kl : 27 < k := by omega
  by_cases km : k ∣ M*i*m
  · by_cases hu : w+24 ≤ 1660000
    · obtain ⟨T,hT,avoid,eq⟩ := residue_small choice kl lo hi (hu.trans lower)
      exact ⟨T,hT.trans (sub _ ((dvd_mul_right ..).trans dp)),avoid,eq⟩
    let A := (M*i*m).properDivisors.filter fun d => ¬ k ∣ d
    have cov : Covers A 1660000 := by
      intro z hz hu'
      obtain ⟨T,hT,avoid,eq⟩ := residue_small choice kl hz (by omega) (hu'.trans lower)
      exact ⟨T,fun d h => mem_filter.mpr ⟨hT h,avoid d h⟩,eq⟩
    have pc := prefix_coprime choice pp mp
    have dv : ∀ x ∈ A, x ∣ M*i*m := fun d h => (Nat.mem_properDivisors.mp (mem_filter.mp h).1).1
    have full := cov.scale cov (by decide) pp.pos (by omega) (scaled_disjoint dv pp pc)
    obtain ⟨T,hT,e⟩ := full w lo (by omega)
    have properties : ∀ d ∈ T, d ∈ a.properDivisors ∧ ¬ k ∣ d := by
      intro d hd
      rcases mem_union.mp (hT hd) with h | h
      · obtain ⟨hd,hn⟩ := mem_filter.mp h
        exact ⟨sub _ ((dvd_mul_right ..).trans dp) hd,hn⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hn⟩ := mem_filter.mp hx
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hx
      refine ⟨sub _ dp (Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd p,
        Nat.mul_lt_mul_of_pos_right lt pp.pos⟩),?_⟩
      exact fun h => hn ((pc.of_dvd_left km).dvd_of_dvd_mul_right h)
    exact ⟨T,fun d h => (properties d h).1,fun d h => (properties d h).2,e⟩
  have choose : ∃ v : ℕ, v.Prime ∧ m < v ∧ 37 ≤ v ∧ v ≤ 7410 ∧ M*i*m*v ∣ a ∧ ¬ k ∣ M*i*m*v := by
    by_cases dv : k ∣ M*i*m*p
    · refine ⟨q,hq,by omega,by omega,qu,dq,?_⟩
      intro h
      have both := Nat.dvd_gcd dv h
      rw [Nat.gcd_mul_left, ((Nat.coprime_primes pp hq).mpr pq.ne).gcd_eq_one,mul_one] at both
      exact km both
    exact ⟨p,pp,mp,hl,by omega,dp,dv⟩
  obtain ⟨v,hv,mv,vl,vu,va,no⟩ := choose
  have cv := prefix_coprime choice hv mv
  have cov := extend_prime (prefix_cover choice) hv cv (by omega)
  have := Nat.mul_le_mul lower vl
  obtain ⟨T,hT,e⟩ := cov w lo (by omega)
  exact ⟨T,hT.trans (sub _ va),fun d h div => no (div.trans (Nat.mem_properDivisors.mp (hT h)).1),e⟩

private theorem lift_blocks {k a b z : ℕ}
    (kp : 0 < k) (ku : k ≤ 4910000) (bl : 100000000 ≤ b)
    (block : Covers a.properDivisors (b*17+24))
    (res : ∀ w : ℕ, 17 < k → 24 ≤ w → w ≤ k+23 →
      ∃ T ⊆ a.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w)
    (lo : 24 ≤ z) (hi : z ≤ b*k) : ∃ T ⊆ (a*k).properDivisors, ∑ d ∈ T, d = z := by
  have sub : a.properDivisors ⊆ (a*k).properDivisors := by
    intro x hx
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases h : z ≤ b*17
  · exact (block.mono sub) z lo (by omega)
  have kl : 17 < k := by
    by_contra! h'
    have := hi.trans (Nat.mul_le_mul_left b h')
    omega
  let w := 24+(z-24)%k
  let y := (z-24)/k
  have eq : w + y*k = z := by
    unfold w y
    rw [mul_comm _ k, add_assoc, Nat.mod_add_div, Nat.add_sub_of_le lo]
  have wu : w < 24+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  obtain ⟨T,hT,avoid,eT⟩ := res w kl (Nat.le_add_right ..) (by omega)
  have yl : 24 ≤ y := by
    by_contra! h'
    have := Nat.mul_le_mul_right k (show y ≤ 23 by omega)
    omega
  have yh : y ≤ b := Nat.le_of_mul_le_mul_right (by omega : y*k ≤ b*k) kp
  obtain ⟨U,hU,eU⟩ := block y yl (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact avoid _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset ?_ ?_, ?_⟩
  · exact hT.trans sub
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, eT]
  · rw [← sum_mul,eU,eq]
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)



private def factor (i m p d e f u v a : ℕ) := 3^d*7^e*17^f*i^u*m^v*p^a
private def core (i m p d e f u v a : ℕ) := 3^(d+3)*7^(e+1)*17^(f+1)*i^(u+1)*m^(v+1)*p^(a+1)
private def sigma (i m p d e f u v a : ℕ) :=
  geom 3 (d+3)*geom 7 (e+1)*geom 17 (f+1)*geom i (u+1)*geom m (v+1)*geom p (a+1)

private def bez (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | l+1, a, b, u, v => if b = 0 then u else bez s l b (a%b) v ((u+s-(a/b*v)%s)%s)

private def rule (n s z : ℕ) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  let L := (2*10^21-1)/n
  let w := u*z%s
  let bound := (g*L+w)/s
  decide (¬ g ∣ z) || (decide (u*n % s = g % s) &&
    (decide (bound = 0) || test bound w g))

private def reject (q n s z : ℕ) : Bool :=
  decide (n ≤ s) || rule n s z fun bound w g =>
    (List.range bound).all fun i =>
      let x := ((i+1)*s-w)/g
      decide (x ≤ q^3)

private def checkGap (p n s z : ℕ) : Bool :=
  rule n s z fun _ _ _ =>
    (List.range (min 1970 (4*n/(n-s))-p)).all fun i =>
      let q := i+(p+1)
      decide (¬ Nat.Coprime 223092870 q) || (List.range 5).all fun j =>
        decide (2*10^21 ≤ n*q^(j+1)*q^3) || reject q (n*q^(j+1)) (s*geom q (j+1)) z

private def certified (i m p d e f u v a : ℕ) : Bool :=
  let s := sigma i m p d e f u v a
  let n := 2*core i m p d e f u v a
  decide (n ≤ s) || (decide (24 ≤ n.gcd s) || (decide (2 ∣ s) && [2,6,14].all (checkGap p n s)))

/-- At each prime, pass only the remaining quotient to the next check. -/
private def scan (cap b limit : ℕ) (test : ℕ → ℕ → Bool) : Bool :=
  (List.range limit).all fun i => decide (cap < b^i) || test (cap / b^i) i

private theorem scan_sound {cap b limit i tail : ℕ} {test : ℕ → ℕ → Bool}
    (ok : scan cap b limit test = true) (hb : 0 < b) (hi : i < limit)
    (ht : 0 < tail) (h : tail * b^i ≤ cap) :
    test (cap / b^i) i = true ∧ tail ≤ cap / b^i := by
  have row := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  have lo := (Nat.le_mul_of_pos_left _ ht).trans h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at row
  exact ⟨row.resolve_left (not_lt_of_ge lo), (Nat.le_div_iff_mul_le (pow_pos hb i)).mpr h⟩

private def checkPrime (i m p : ℕ) : Bool :=
  decide (¬ m < p) || decide (¬ Nat.Coprime 223092870 p) ||
    scan (min 4910000 ((10^21-1)/(M*i*m*p^5))) p 5 fun c a =>
    scan c m 5 fun c v =>
    scan c i 6 fun c u =>
    scan c 17 6 fun c f =>
    scan c 7 9 fun c e =>
    scan c 3 15 fun _ d => certified i m p d e f u v a

set_option maxRecDepth 4096 in
private theorem table {i m : ℕ} (choice : Pair i m) :
    ((List.range 869).all (fun j => checkPrime i m (j+31))) = true := by
  rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

private theorem wheel {p : ℕ} (hp : p.Prime) (pl : 29 ≤ p) : Nat.Coprime 223092870 p := by
  change Nat.Coprime (2*3*5*7*11*13*17*19*23) p
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)).symm

/-- The product and divisor sum have relative difference at most D/q
    measured against the larger quantity, if all D primes are at least q. -/
private def Ratio (q D x y : ℕ) : Prop := x ≤ y ∧ q*y ≤ q*x + D*y

private theorem ratio_one {q p : ℕ} (hp : q ≤ p) (i : ℕ) :
    Ratio q 1 (p^i) (geom p i) := by
  have id : p*geom p i + 1 = p*p^i + geom p i := by
    induction i with
    | zero => simp [geom]
    | succ i ih => rw [geom,mul_add,pow_succ' p i]; omega
  have le : p^i ≤ geom p i := by cases i <;> simp [geom]
  have h := Nat.mul_le_mul_right (geom p i-p^i) hp
  rw [Nat.mul_sub, Nat.mul_sub] at h
  exact ⟨le, by omega⟩

private theorem Ratio.mul {q d e x y u v : ℕ} (a : Ratio q d x y) (b : Ratio q e u v) :
    Ratio q (d+e) (x*u) (y*v) := by
  refine ⟨Nat.mul_le_mul a.1 b.1, ?_⟩
  calc
    q*(y*v) ≤ (q*x+d*y)*v := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ a.2
    _ = (q*v)*x + d*(y*v) := by ring
    _ ≤ (q*u+e*v)*x + d*(y*v) := Nat.add_le_add_right (Nat.mul_le_mul_right _ b.2) _
    _ = q*(x*u)+d*(y*v)+(e*v)*x := by ring
    _ ≤ q*(x*u)+d*(y*v)+(e*v)*y := Nat.add_le_add_left (Nat.mul_le_mul_left _ a.1) _
    _ = q*(x*u)+(d+e)*(y*v) := by ring

private theorem Ratio.bound {p d x y n s z : ℕ} (rat : Ratio p d x y)
    (eq : s*y = n*x+z) (defic : s < n) (xp : 0 < x) :
    p ≤ d*n/(n-s) := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt defic)).mpr
  have low : p*n*y ≤ p*s*y + d*n*y := calc
    p*n*y = n*(p*y) := by ring
    _ ≤ n*(p*x + d*y) := Nat.mul_le_mul_left _ rat.2
    _ = p*(n*x) + d*n*y := by ring
    _ ≤ p*(s*y) + d*n*y := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    _ = p*s*y + d*n*y := by ring
  rw [Nat.mul_sub]
  have := Nat.le_of_mul_le_mul_right (show p*n*y ≤ (p*s+d*n)*y by rw [add_mul]; exact low) (xp.trans_le rat.1)
  omega

/-- Multiplying s*y = n*t+z by u satisfying u*n ≡ gcd(n,s) [MOD s]
    places the tail product in an explicitly bounded progression. -/
private theorem rule_sound {n s t y z : ℕ} {test : ℕ → ℕ → ℕ → Bool}
    (cert : rule n s z test = true) (hn : 0 < n) (hs : 0 < s) (ht : 0 < t)
    (sz : n*t < 2*10^21) (he : s*y = n*t+z) :
    ∃ B w g h, 0 < h ∧ h ≤ B ∧ (h*s-w)/g = t ∧ test B w g = true := by
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  have dg : g ∣ z := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n s) t)).mpr
    (he ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right n s) y : g ∣ n*t + z)
  unfold rule at cert
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨hm,tab⟩ := cert.resolve_left (not_not.mpr dg)
  have aux : g*t + u*z%s ≡ u*n*t + u*z [MOD s] :=
    ((show u*n ≡ g [MOD s] from hm).symm.mul_right t).add (Nat.mod_mod _ _)
  rw [mul_assoc u n t, ← mul_add, ← he] at aux
  have dd := Nat.modEq_zero_iff_dvd.mp (aux.trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_mul_right s y) u)))
  obtain ⟨h, eh⟩ := dd
  rw [mul_comm s] at eh
  have lim : t ≤ (2*10^21-1)/n := (Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm t n]; omega)
  have hlim : h ≤ (g*((2*10^21-1)/n)+u*z%s)/s := (Nat.le_div_iff_mul_le hs).mpr
    (eh ▸ Nat.add_le_add_right (Nat.mul_le_mul_left g lim) _)
  have et : (h*s-u*z%s)/g = t := by
    rw [← eh, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left s hn)]
  have hpos : 0 < h := by
    by_contra! hz
    rw [show h = 0 by omega, zero_mul] at eh
    have := Nat.mul_pos (Nat.gcd_pos_of_pos_left s hn) ht
    unfold g at eh
    omega
  exact ⟨_,_,_,h,hpos,hlim,et,tab.resolve_left (Nat.ne_of_gt (hpos.trans_le hlim))⟩

private theorem reject_sound {n s q r x y z : ℕ} (cert : reject q n s z = true)
    (hs : 0 < s) (de : s < n) (sz : n*x < 2*10^21) (he : s*y = n*x+z)
    (qr : q < r) (rx : r^3 ≤ x) : False := by
  have xl := (Nat.pow_lt_pow_left qr (by decide : 3 ≠ 0)).trans_le rx
  have xp : 0 < x := by omega
  simp only [reject,Bool.or_eq_true, decide_eq_true_eq] at cert
  obtain ⟨B,w,g,h,hp,hu,et,rows⟩ := rule_sound (cert.resolve_left (not_le.mpr de))
    (hs.trans de) hs xp sz he
  have row := List.all_eq_true.mp rows (h-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hp, et, decide_eq_true_eq] at row
  exact not_le.mpr xl row

private theorem checkGap_sound {n s p q r j x y z : ℕ} (cert : checkGap p n s z = true)
    (hs : 0 < s) (de : s < n) (sz : n*q^(j+1)*x < 2*10^21)
    (he : s*geom q (j+1)*y = n*q^(j+1)*x+z)
    (deq : s*geom q (j+1) < n*q^(j+1)) (pl : 29 ≤ p) (pq : p < q) (qr : q < r)
    (hq : q.Prime) (hr : r.Prime) (qu : q ≤ 1970) (ju : j < 5)
    (ratq : Ratio q 3 x y) (rx : r^3 ≤ x) : False := by
  have xp := (pow_pos hr.pos 3).trans_le rx
  have hx := Nat.mul_pos (pow_pos hq.pos (j+1)) xp
  have full := (ratio_one (le_refl q) (j+1)).mul ratq
  have size := sz
  have eq := he
  rw [mul_assoc] at size
  rw [mul_assoc, mul_assoc n] at eq
  unfold checkGap at cert
  obtain ⟨_,_,_,_,_,_,_,rows⟩ := rule_sound cert (hs.trans de) hs hx size eq
  have lim : q ≤ min 1970 (4*n/(n-s)) := le_min qu (full.bound eq de hx)
  have row := List.all_eq_true.mp rows (q-(p+1)) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel pq, Bool.or_eq_true, decide_eq_true_eq] at row
  have test := List.all_eq_true.mp (row.resolve_left (not_not.mpr (wheel hq (by omega))))
    j (List.mem_range.mpr ju)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at test
  have low := (Nat.mul_le_mul_left (n*q^(j+1)) ((Nat.pow_le_pow_left qr.le 3).trans rx)).trans_lt sz
  have hg := Nat.mul_pos hs ((pow_pos hq.pos (j+1)).trans_le (ratio_one (le_refl q) (j+1)).1)
  exact reject_sound (test.resolve_left (not_le.mpr low)) hg deq sz he qr rx

private theorem gaps {i m p d e f u v a x y z q r j : ℕ} (choice : Pair i m)
    (mp : m < p) (hp : p.Prime) (pl : 31 ≤ p) (pu : p < 900) (zp : 0 < z)
    (budget : factor i m p d e f u v a * (M*i*m*p^5) < 10^21)
    (ku : factor i m p d e f u v a ≤ 4910000) (size : core i m p d e f u v a * q^(j+1) * x < 10^21)
    (defic : sigma i m p d e f u v a < 2*core i m p d e f u v a)
    (eq : sigma i m p d e f u v a * geom q (j+1)*y = 2*(core i m p d e f u v a * q^(j+1) * x)+z)
    (deq : sigma i m p d e f u v a * geom q (j+1) < 2*(core i m p d e f u v a * q^(j+1)))
    (pq : p < q) (qr : q < r) (hq : q.Prime) (hr : r.Prime)
    (qu : q ≤ 1970) (ju : j < 5)
    (ratq : Ratio q 3 x y) (rx : r^3 ≤ x) :
    24 ≤ z ∨ 2 ∣ z ∧ z ∉ [2,6,14] := by
  obtain ⟨ip,il,im,_,ml,_⟩ := pair_info choice
  have ipos := ip.pos
  have kp : 0 < p := by omega
  have mp0 : 0 < m := by omega
  have fac : 0 < factor i m p d e f u v a := by unfold factor; positivity
  have du : d < 15 := by
    by_contra! h
    have dv : 3^15 ∣ factor i m p d e f u v a := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 3 h) _) _) _) _) _
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have eu : e < 9 := by
    by_contra! h
    have dv : 7^9 ∣ factor i m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 7 h) _) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have fu : f < 6 := by
    by_contra! h
    have dv : 17^6 ∣ factor i m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 17 h) _) _) _) _)
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have uu : u < 6 := by
    by_contra! h
    have dv : i^6 ∣ factor i m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow i h) _) _) _)
    exact absurd ((Nat.pow_le_pow_left il 6).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have vu : v < 5 := by
    by_contra! h
    have dv : m^5 ∣ factor i m p d e f u v a :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow m h) _) _)
    exact absurd ((Nat.pow_le_pow_left (by omega : 29 ≤ m) 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have au : a < 5 := by
    by_contra! h
    have dv : p^5 ∣ factor i m p d e f u v a :=
      (dvd_mul_of_dvd_right (pow_dvd_pow p h) _)
    exact absurd ((Nat.pow_le_pow_left pl 5).trans ((Nat.le_of_dvd fac dv).trans ku)) (by decide)
  have tab := List.all_eq_true.mp (table choice) (p-31) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel pl] at tab
  have cop := wheel hp (by omega)
  simp only [checkPrime, Bool.or_eq_true, decide_eq_true_eq] at tab
  have scanned := tab.resolve_left (fun h => h.elim (fun h => h mp) (fun h => h cop))
  have rem : factor i m p d e f u v a ≤ (10^21-1)/(M*i*m*p^5) := by
    apply (Nat.le_div_iff_mul_le (by unfold M; positivity : 0 < M*i*m*p^5)).mpr
    omega
  have rem := le_min ku rem
  unfold factor at rem
  obtain ⟨t1,h1⟩ := scan_sound scanned kp au (by positivity) rem
  obtain ⟨t2,h2⟩ := scan_sound t1 mp0 vu (by positivity) h1
  obtain ⟨t3,h3⟩ := scan_sound t2 ipos uu (by positivity) h2
  obtain ⟨t4,h4⟩ := scan_sound t3 (by decide) fu (by positivity) h3
  obtain ⟨t5,h5⟩ := scan_sound t4 (by decide) eu (by positivity) h4
  obtain ⟨cert,_⟩ := scan_sound t5 (by decide) du Nat.one_pos (by simpa using h5 : 1 * 3^d ≤ _)
  simp only [certified, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  have checks := cert.resolve_left (not_le.mpr defic)
  have hn : 0 < 2 * core i m p d e f u v a := by unfold core; positivity
  have hs : 0 < sigma i m p d e f u v a := by
    have pos : ∀ r i, 0 < geom r i := by
      intro r i
      induction i with
      | zero => exact Nat.one_pos
      | succ i ih => exact Nat.add_pos_left ih _
    unfold sigma
    repeat' first | apply Nat.mul_pos | exact pos ..
  rw [← mul_assoc 2, ← mul_assoc 2] at eq
  rw [← mul_assoc 2] at deq
  have sz : 2*core i m p d e f u v a*q^(j+1)*x < 2*10^21 := by
    rw [mul_assoc 2, mul_assoc 2]; omega
  rcases checks with cg | checks
  · left
    have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.gcd_dvd_right (2*core i m p d e f u v a) (sigma i m p d e f u v a)) (geom q (j+1))) y
    rw [eq] at dv
    have add := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.gcd_dvd_left (2*core i m p d e f u v a) (sigma i m p d e f u v a)) (q^(j+1))) x)).mp dv
    exact cg.trans (Nat.le_of_dvd zp add)
  right
  constructor
  · have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left checks.1 (geom q (j+1))) y
    rw [eq] at dv
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) x)).mp dv
  intro hz
  exact checkGap_sound (List.all_eq_true.mp checks.2 z hz) hs defic sz eq deq (by omega) pq qr hq hr qu ju ratq rx

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {i m p : ℕ} (choice : Pair i m) (pp : p.Prime) (mp : m < p) (d e f u v a : ℕ) :
    ∑ x ∈ (core i m p d e f u v a).divisors, x = sigma i m p d e f u v a := by
  obtain ⟨ip,il,im,hm,ml,_⟩ := pair_info choice
  unfold core sigma
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+1)*17^(f+1)*i^(u+1)*m^(v+1)) (p^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes hm pp).mpr mp.ne
                    | exact (Nat.coprime_primes ip pp).mpr (by omega)
                    | exact small_coprime pp (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+1)*17^(f+1)*i^(u+1)) (m^(v+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals first | exact (Nat.coprime_primes ip hm).mpr im.ne
                    | exact small_coprime hm (by omega) (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+1)*17^(f+1)) (i^(u+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact small_coprime ip il (by decide) (by decide))]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)*7^(e+1)) (17^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3^(d+3)) (7^(e+1)) from by
    simp only [Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [geom_eq (by decide : Nat.Prime 3), geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 17), geom_eq ip,
    geom_eq hm, geom_eq pp]

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private theorem upper {u q j z : ℕ} (hu : 0 < u) (hq : q.Prime) (hc : u.Coprime q)
    (hd : ∀ x ∈ (u*q^(j+1)).properDivisors, x.Deficient)
    (hz : ∑ i ∈ (u*q^(j+1)).divisors, i = 2*(u*q^(j+1)) + z) : z ≤ 2*u*q^j := by
  have lt := lt_mul_of_one_lt_right hu (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have s1 := sigma_lt hd (dvd_mul_right ..) lt
  have sublt : u*q^j < u*q^(j+1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hu (pow_pos hq.pos _)) hq.one_lt
  have s2 := sigma_lt hd (mul_dvd_mul_left u (pow_dvd_pow q (Nat.le_succ j))) sublt
  rw [(hc.pow_right j).sum_divisors_mul, geom_eq hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, geom_eq hq, geom, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega


private theorem not_weird {i m d e f u v a p q r s t j l b c : ℕ}
    (choice : Pair i m) (hm : m.Prime) (mp : m < p) (pp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hl : 31 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    let n := core i m p d e f u v a * q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  obtain ⟨ip,il,im,_,ml,_⟩ := pair_info choice
  have ipos := ip.pos
  have mpos := hm.pos
  have pl := pp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  have step : ∀ a ∈ [(32,37),(38,41),(42,43),(44,47)], ∀ i ∈ List.range 47,
      a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by decide +kernel
  have advance : ∀ a ∈ [(32,37),(38,41),(42,43),(44,47)], ∀ i, a.1 ≤ i → Nat.Prime i → a.2 ≤ i := by
    intro a ha i h hp
    by_cases lt : i < 47
    · exact step a ha i (List.mem_range.mpr lt) h hp
    exact le_trans ((by decide : ∀ a ∈ [(32,37),(38,41),(42,43),(44,47)], a.2 ≤ 47) a ha) (by omega)
  have q37 : 37 ≤ q := advance (32,37) (by simp) q (by omega) hq
  have r41 : 41 ≤ r := advance (38,41) (by simp) r (by omega) hr
  have s43 : 43 ≤ s := advance (42,43) (by simp) s (by omega) hs
  have t47 : 47 ≤ t := advance (44,47) (by simp) t (by omega) ht
  let k := factor i m p d e f u v a * q^j*r^l*s^b*t^c
  have kp : 0 < k := by unfold k factor; positivity
  have nk : n = M*i*m*p*q*r*s*t*k := by
    unfold n core M k factor
    rw [pow_add 3 d 3, pow_succ 7, pow_succ 17, pow_succ i, pow_succ m, pow_succ p, pow_succ q,
      pow_succ r, pow_succ s, pow_succ t]
    ring
  have bound := sz
  rw [nk] at bound
  have base := Nat.mul_le_mul (Nat.mul_le_mul_left M il) ml
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base hl) q37) r41) s43
  have ku : k ≤ 4910000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low t47)).trans_lt bound
    change 2143071*31*37*41*43*47*k < 10^21 at this
    omega
  have tu : t ≤ 231000000 := by
    have := (Nat.mul_le_mul_right t low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 2143071*31*37*41*43*t < 10^21 at this
    omega
  have qu : q ≤ 1970 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) (by omega : 1970 ≤ q)) (by omega : 1970 ≤ r))
      (by omega : 1970 ≤ s)) (by omega : 1970 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have ru : r ≤ 7410 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul base hl) q37) (by omega : 7410 ≤ r))
      (by omega : 7410 ≤ s)) (by omega : 7410 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have p5 : M*i*m*p^5 ≤ M*i*m*p*q*r*s*t := by
    rw [show M*i*m*p^5 = M*i*m*p*p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl _) pq.le) (by omega)) (by omega)) (by omega)
  have pu : p < 900 := by
    by_contra! h
    have := ((Nat.mul_le_mul base (Nat.pow_le_pow_left h 5)).trans p5).trans_lt
      ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have fc : ∀ w : ℕ, w.Prime → p < w → (core i m p d e f u v a).Coprime w := by
    intro w hv pv
    have C := (prefix_coprime choice hv (by omega)).mul_left
      ((Nat.coprime_primes pp hv).mpr pv.ne)
    unfold core
    change Nat.Coprime (3^3*7*17*i*m*p) w at C
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)] at C ⊢
    exact C
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have lo : 24 ≤ z+1 ∨ 2 ∣ z+1 ∧ z+1 ∉ [2,6,14] := by
    let x := r^(l+1)*s^(b+1)*t^(c+1)
    let y := geom r (l+1)*geom s (b+1)*geom t (c+1)
    have split : n = core i m p d e f u v a*q^(j+1)*x := by unfold n x; simp only [mul_assoc]
    have qcop := (fc q hq pq).pow_right (j+1)
    have cp : (core i m p d e f u v a*q^(j+1)).Coprime x := by
      unfold x
      simp only [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (Nat.succ_pos _),
        Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)]
      exact ⟨⟨⟨fc r hr (by omega),(Nat.coprime_primes hq hr).mpr qr.ne⟩,
        ⟨fc s hs (by omega),(Nat.coprime_primes hq hs).mpr (by omega)⟩⟩,
        ⟨fc t ht (by omega),(Nat.coprime_primes hq ht).mpr (by omega)⟩⟩
    have sx : ∑ i ∈ x.divisors, i = y := by
      have c₁ := (Nat.coprime_primes hr hs).mpr rs.ne
      have c₂ := (Nat.coprime_primes hr ht).mpr (show r ≠ t by omega)
      have c₃ := (Nat.coprime_primes hs ht).mpr st.ne
      unfold x y
      rw [(((c₂.pow_left _).mul_left (c₃.pow_left _)).pow_right _).sum_divisors_mul,
        ((c₁.pow_left _).pow_right _).sum_divisors_mul, geom_eq hr, geom_eq hs, geom_eq ht]
    rw [split, cp.sum_divisors_mul, sx, qcop.sum_divisors_mul,core_sum choice pp mp, geom_eq hq] at excess
    have rx : r^3 ≤ x := by
      rw [show r^3 = r*r*r by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero _) r)
        (rs.le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) s)))
        ((by omega : r ≤ t).trans (Nat.le_self_pow (Nat.succ_ne_zero _) t))
    have xp := (one_lt_pow₀ hr.one_lt (by decide : 3 ≠ 0)).trans_le rx
    have l₁ := lt_mul_of_one_lt_right (by unfold core; positivity : 0 < core i m p d e f u v a)
      (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
    have l₂ := lt_mul_of_one_lt_right ((by unfold core; positivity : 0 < core i m p d e f u v a).trans l₁) xp
    rw [split] at hd
    have defic := sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (l₁.trans l₂)
    have deq := sigma_lt hd (dvd_mul_right ..) l₂
    rw [core_sum choice pp mp] at defic
    rw [qcop.sum_divisors_mul, core_sum choice pp mp, geom_eq hq] at deq
    have dv : factor i m p d e f u v a ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    have fk := Nat.le_of_dvd kp dv
    have budget : factor i m p d e f u v a * (M*i*m*p^5) < 10^21 := by
      rw [mul_comm]
      exact (Nat.mul_le_mul p5 fk).trans_lt bound
    have ju : j < 5 := by
      by_contra! h
      have d5 : q^5 ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow q h) _) _) _) _
      exact absurd ((Nat.pow_le_pow_left q37 5).trans ((Nat.le_of_dvd kp d5).trans ku)) (by decide)
    have ratio : ∀ v ≤ r, Ratio v 3 x y := fun v hv =>
      ((ratio_one hv (l+1)).mul (ratio_one (hv.trans rs.le) (b+1))).mul
        (ratio_one (by omega) (c+1))
    exact gaps choice mp pp hl pu (Nat.succ_pos _) budget (fk.trans ku) (split ▸ sz) defic excess deq pq qr hq hr qu ju
      (ratio q qr.le) rx
  have hi : z+1 ≤ 2*M*i*m*p*q*r*s*k := by
    let pref := core i m p d e f u v a*q^(j+1)*r^(l+1)*s^(b+1)
    have hv : 0 < pref := by unfold pref core; positivity
    have cv : pref.Coprime t := by
      unfold pref
      rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
      exact ⟨⟨⟨fc t ht (by omega), ((Nat.coprime_primes hq ht).mpr (by omega)).pow_left _⟩,
        ((Nat.coprime_primes hr ht).mpr (by omega)).pow_left _⟩, ((Nat.coprime_primes hs ht).mpr st.ne).pow_left _⟩
    have h := Nat.mul_le_mul_right t (upper (j := c) hv ht cv hd excess)
    have hn : pref*t^(c+1) = M*i*m*p*q*r*s*t*k := nk
    apply Nat.le_of_mul_le_mul_right _ tp
    refine h.trans (le_of_eq ?_)
    rw [mul_assoc (2*pref),← pow_succ,mul_assoc 2 pref,hn]
    ring
  have dm : M*i*m ∣ M*i*m*p*q*r*s*t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _
  have dq : M*i*m*q ∣ M*i*m*p*q*r*s*t := by
    rw [mul_right_comm (M*i*m) p q]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
  have dr : M*i*m*r ∣ M*i*m*p*q*r*s*t := by
    rw [mul_right_comm (M*i*m*p) q r, mul_right_comm (M*i*m) p r]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
  have bl : 100000000 ≤ 2*M*i*m*p*q*r*s := by
    have := Nat.mul_le_mul_left 2 low
    simp only [← mul_assoc] at this
    exact le_trans (by decide) this
  have block := blocks hm choice mp pp hq hr hs ht hl pq qr rs st t47 tu pu qu ru
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases large : 24 ≤ z+1
    · rw [nk]
      refine lift_blocks kp ku bl block ?_ large hi
      exact fun w kl => residue choice (by omega) hq hr q37 qr ru dq dr (by unfold M; positivity) ku kl
    have small : ∀ i ∈ List.range 24, 0 < i → 2 ∣ i → i ∉ [2,6,14] → possible seed i = true := by
      decide +kernel
    have lo := lo.resolve_left large
    have cert := small (z+1) (List.mem_range.mpr (by omega)) (Nat.succ_pos _) lo.1 lo.2
    obtain ⟨T,hT,eT⟩ := possible_sound (by decide : seed.Nodup) cert
    refine ⟨T, ?_, eT⟩
    intro u hu
    have ds : ∀ d ∈ seed.toFinset, d ∣ M ∧ d < M := by decide
    obtain ⟨dvd,lt⟩ := ds u (hT hu)
    have mn : M ∣ n := by rw [nk]; exact dvd_mul_of_dvd_left (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right ..) _) dm) _
    exact Nat.mem_properDivisors.mpr ⟨dvd.trans mn,
      lt.trans_le (Nat.le_of_dvd (by unfold n core; positivity) mn)⟩
  obtain ⟨T,hT,he⟩ := repr
  apply hw.2
  have np : 0 < n := by unfold n core; positivity
  refine ⟨np, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem free_slot {p v : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,v,false) :: L) xs) :
    ∃ e ys, xs = (p,e+v) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : v ≤ i := hf.2.2.1
  exact ⟨i-v, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private theorem closes {i m : ℕ} (choice : Pair i m)
    (hm : m.Prime)
    (xs ys : List (ℕ × ℕ))
    (hx : List.Forall₂ Fits [(3,3,false),(7,1,false),(17,1,false),(i,1,false),(m,1,false)] xs)
    (hy : ys.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧
        0 < x.2 ∧ rest (x.1 + 2)) (fun _ : ℕ => True) (m+2)) (hlen : ys.length = 5) :
    let n := ((xs ++ ys).map fun (q,j) => q^j).prod
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  obtain ⟨⟨p,jp⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨r,l⟩,⟨s,b⟩,⟨t,c⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨mp, _, hp, _, hi, ql, _, hq, _, hj, hqr, _, hr, _, hl, hrs, _, hs, _, hb, hst, _, ht, _, hc, _⟩ := hy
  obtain ⟨d, _, rfl, h₃⟩ := free_slot hx
  obtain ⟨e, _, rfl, h₄⟩ := free_slot h₃
  obtain ⟨f, _, rfl, h₅⟩ := free_slot h₄
  obtain ⟨u, _, rfl, h₇⟩ := free_slot h₅
  obtain ⟨v, _, rfl, h₆⟩ := free_slot h₇
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain rfl := List.forall₂_nil_left_iff.mp h₆
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact not_weird (d := d) (e := e) (f := f) (u := u) (v := v) (a := a) (j := j) (l := l) (b := b) (c := c)
    choice hm (by omega) hp hq hr hs ht (by have := pair_info choice; omega) (by omega) (by omega) (by omega) (by omega)

private theorem add_slot {xs : List (ℕ × ℕ)} {slots : List (ℕ × ℕ × Bool)} {p e : ℕ}
    (h : List.Forall₂ Fits slots xs) (hp : p.Prime) (he : 0 < e) :
    List.Forall₂ Fits (slots ++ [(p,1,false)]) (xs ++ [(p,e)]) := by
  induction h with
  | nil => exact .cons ⟨hp,rfl,he,by simp⟩ .nil
  | cons hf _ ih => exact .cons hf ih

end OMA.SeventeenSplit

open OMA.SeventeenSplit

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro cases' xs ys h hpairs
  obtain ⟨h₂,h₂₉,h₃₃,h₄₅,_,_,h₂₃,h₃₁,_⟩ := cases'
  obtain ⟨hx,hy,hlen⟩ := h
  obtain ⟨d,xs₂,rfl,hxs⟩ := free_slot hx
  obtain ⟨⟨i,u⟩,ys₆,rfl,len₆⟩ := List.length_eq_succ_iff.mp hlen
  simp only [List.foldr_cons] at hy
  obtain ⟨il,i2,ip,io,up,rest⟩ := hy
  have isplit : i = 23 ∨ 29 ≤ i := by
    by_cases h : 29 ≤ i
    · exact Or.inr h
    left
    exact (by decide : ∀ x ∈ List.range 29, 21 ≤ x → Nat.Prime x → x = 23) i
      (List.mem_range.mpr (by omega)) il ip
  by_cases low : d = 0
  · subst d
    have hx2 : List.Forall₂ Fits [(3,2,true),(7,1,false),(17,1,false)] ((3,0+2)::xs₂) :=
      .cons ⟨by decide,rfl,le_rfl,fun _ => rfl⟩ hxs
    rcases isplit with rfl|le
    · obtain ⟨⟨m,v⟩,ys₅,rfl,len₅⟩ := List.length_eq_succ_iff.mp len₆
      simp only [List.foldr_cons] at rest
      obtain ⟨ml,m2,pm,mo,vp,more⟩ := rest
      have ml' : 29 ≤ m := by
        by_contra! h
        exact (by decide : ∀ x ∈ List.range 29, 25 ≤ x → ¬ Nat.Prime x) m
          (List.mem_range.mpr h) ml pm
      have hx' := add_slot hx2 ip up
      have eq : ((3,0+2)::xs₂) ++ (23,u)::(m,v)::ys₅ = (((3,0+2)::xs₂) ++ [(23,u)]) ++ (m,v)::ys₅ := by simp
      rw [eq] at hpairs ⊢
      exact h₂₃ _ _ ⟨hx',⟨ml',m2,pm,mo,vp,more⟩,len₆⟩ hpairs
    exact h₂ _ _ ⟨hx2,⟨le,i2,ip,io,up,rest⟩,by simp [len₆]⟩ hpairs
  have hx3 : List.Forall₂ Fits [(3,3,false),(7,1,false),(17,1,false)] ((3,d+2)::xs₂) :=
    .cons ⟨(by decide : Nat.Prime 3),rfl,by dsimp; omega,by simp⟩ hxs
  by_cases high : 33 ≤ i
  · exact h₃₃ _ _ ⟨hx3,⟨high,i2,ip,io,up,rest⟩,by simp [len₆]⟩ hpairs
  have small : i = 23 ∨ i = 29 ∨ i = 31 := by
    exact (by decide +kernel : ∀ x ∈ List.range 33, 21 ≤ x → Nat.Prime x → x = 23 ∨ x = 29 ∨ x = 31)
      i (List.mem_range.mpr (by omega)) il ip
  have hx' := add_slot hx3 ip up
  have eq : ((3,d+2)::xs₂) ++ (i,u)::ys₆ = (((3,d+2)::xs₂) ++ [(i,u)]) ++ ys₆ := by simp
  rw [eq] at hpairs ⊢
  by_cases mid : i = 29
  · subst i
    exact h₂₉ _ _ ⟨hx',rest,len₆⟩ hpairs
  obtain ⟨⟨m,v⟩,ys₅,rfl,len₅⟩ := List.length_eq_succ_iff.mp len₆
  simp only [List.foldr_cons] at rest
  obtain ⟨ml,m2,pm,mo,vp,more⟩ := rest
  have hx'' := add_slot hx' pm vp
  have eq' : (((3,d+2)::xs₂) ++ [(i,u)]) ++ (m,v)::ys₅ =
      ((((3,d+2)::xs₂) ++ [(i,u)]) ++ [(m,v)]) ++ ys₅ := by simp
  by_cases early : i = 23 ∧ 31 ≤ m
  · obtain ⟨rfl,le⟩ := early
    exact h₃₁ _ _ ⟨hx',⟨le,m2,pm,mo,vp,more⟩,len₆⟩ hpairs
  by_cases late : i = 31 ∧ 45 ≤ m
  · obtain ⟨rfl,le⟩ := late
    exact h₄₅ _ _ ⟨hx',⟨le,m2,pm,mo,vp,more⟩,len₆⟩ hpairs
  suffices pair : Pair i m by
    rw [eq']
    exact closes pair pm _ _ hx'' more len₅
  rcases small with rfl|rfl|rfl
  · exact Or.inl ⟨rfl,(by decide +kernel : ∀ x ∈ List.range 31, 25 ≤ x → Nat.Prime x → x = 29)
      m (List.mem_range.mpr (by omega)) ml pm⟩
  · contradiction
  · have hm := (by decide +kernel : ∀ x ∈ List.range 45, 33 ≤ x → Nat.Prime x → x = 37 ∨ x = 41 ∨ x = 43)
      m (List.mem_range.mpr (by omega)) ml pm
    unfold Pair; omega

