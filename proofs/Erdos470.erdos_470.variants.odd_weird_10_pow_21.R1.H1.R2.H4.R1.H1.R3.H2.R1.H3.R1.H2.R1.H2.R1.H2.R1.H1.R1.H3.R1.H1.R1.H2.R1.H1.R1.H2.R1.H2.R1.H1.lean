import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- The exact exponent at 5 and a singleton among the last four primes
force an excess congruent to 6 modulo 12. The proper divisors of
B = 3²·5·37·41 represent every such excess below 146, then a whole
interval. Euler bounds give u < 67 for the next prime. Lift the interval
over all six primes, using divisors of B·u to correct large residues.
No special subcase at 43,47,53 is needed. See Fang, arXiv:2207.12906
for the computational bound. -/

namespace OMA.OddWeirdSix3741
open Finset

/-- All sums in the interval from 146 to `n - 146` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 146 ≤ z → z + 146 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 291 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 146 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 292 ≤ m) (hp : 0 < p) (hw : 146 * p + 292 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-146) * p) := by
  intro z lo hi
  by_cases hz : z + 146 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-146)/p) (m-146)
  have yl : 146 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 146 := min_le_right _ _
  have ylo : y * p ≤ z - 146 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 146 ≤ n := by
    unfold y
    rcases le_total ((z-146)/p) (m-146) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-146) hp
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

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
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
  | n, d :: L => decide (d + 291 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n : ℕ} (base : Covers A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) :
    Covers (A ∪ L.toFinset) (n + L.sum) := by
  induction L generalizing A n with
  | nil => simpa using base
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have step := base.adjoin (dis d (by simp)) ok.1
    have hdis : ∀ a ∈ L, a ∉ insert d A := by
      intro a ha ha'
      rcases mem_insert.mp ha' with rfl | h
      · exact hd ha
      · exact dis a (List.mem_cons_of_mem _ ha) h
    simpa [add_assoc] using ih step hn hdis ok.2

private def B : ℕ := 3^2*5*37*41

private def seed : List ℕ := [1, 3, 5, 9, 15, 37, 41, 45, 111, 123, 185]
private def more : List ℕ :=
  [205, 333, 369, 555, 615, 1517, 1665, 1845, 4551, 7585, 13653, 22755]

private theorem seed_cover : Covers seed.toFinset 575 := by
  have cert : (List.range 284).all (fun i => possible seed (i+146)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-146) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

private theorem checked :
    (seed ++ more).Nodup ∧ (∀ x ∈ seed ++ more, x ∣ B ∧ x < B) := by decide +kernel

private theorem first : Covers B.properDivisors (55900+146) := by
  obtain ⟨_,hm,dis⟩ := List.nodup_append.mp checked.1
  have hd : ∀ d ∈ more, d ∉ seed.toFinset := fun d hd hs =>
    dis d (List.mem_toFinset.mp hs) d hd rfl
  have cov := extend_list seed_cover hm hd (by decide)
  intro z lo hi
  refine (cov.mono ?_) z lo (hi.trans (by decide))
  intro d hd
  rw [← List.toFinset_append] at hd
  exact Nat.mem_properDivisors.mpr (checked.2 d (List.mem_toFinset.mp hd))

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_scaled {A : Finset ℕ} {a p M : ℕ} (ha : ∀ x ∈ A, x ∣ a) (hm : M ∣ a) :
    ∀ x ∈ A ∪ M.properDivisors.image (· * p), x ∣ a*p := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact (ha x h).trans (dvd_mul_right _ _)
  obtain ⟨d, hd, rfl⟩ := mem_image.mp h
  exact mul_dvd_mul_right (((Nat.mem_properDivisors.mp hd).1).trans hm) _

private theorem multiply_cover {a n p : ℕ} (h : Covers a.properDivisors (n+146))
    (hp : p.Prime) (hc : a.Coprime p) (hn : 146*p+146 ≤ n) :
    Covers (a*p).properDivisors (n*p+146) := by
  have hd : ∀ d ∈ a.properDivisors, d ∣ a := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := h.scale h (by omega) hp.pos (by omega) (scaled_disjoint hd hp hc)
  rw [Nat.add_sub_cancel] at cov
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro d h'
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) d h', ?_⟩
  rcases mem_union.mp h' with h' | h'
  · exact (Nat.mem_properDivisors.mp h').2.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h'
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hb).2 hp.pos

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 43 ≤ p) : B.Coprime p := by
  unfold B
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (by decide : 0 < 2)]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) : (m*p).Coprime q := by
  refine cm.mul_left (hp.coprime_iff_not_dvd.mpr ?_)
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem initial {u : ℕ} (hu : u.Prime) (ul : 43 ≤ u) (uu : u < 67) :
    Covers (B*u).properDivisors (2400000+146) := by
  have cov := multiply_cover first hu (coprime_B hu ul) (by omega)
  intro z lo hi
  exact cov z lo (by omega)

private theorem triple {u t s : ℕ} (hu : u.Prime) (ul : 43 ≤ u) (uu : u < 67) (ut : u+2 ≤ t)
    (ht : t.Prime) (tl : 45 ≤ t) (tu : t < 10000) (hs : s.Prime) (ts : t+2 ≤ s) (su : s < 10000) :
    Covers (B*u*t*s).properDivisors (4000000000+146) := by
  have init := multiply_cover (initial hu ul uu) ht (step hu ht (by omega) (coprime_B ht (by omega))) (by omega)
  have cs := step ht hs (by omega) (step hu hs (by omega) (coprime_B hs (by omega)))
  have a := multiply_cover init hs cs (by omega)
  have large := Nat.mul_le_mul (Nat.mul_le_mul_left 2400000 tl) (show 47 ≤ s by omega)
  intro z lo hi
  exact a z lo (by omega)

private theorem blocks {u t s r p q : ℕ} (hu : u.Prime) (ul : 43 ≤ u) (uu : u < 67) (ut : u+2 ≤ t)
    (ht : t.Prime) (tl : 45 ≤ t) (tu : t < 10000)
    (hs : s.Prime) (ts : t+2 ≤ s) (su : s < 10000) (hr : r.Prime) (sr : s+2 ≤ r) (ru : r < 1000000)
    (hp : p.Prime) (hq : q.Prime) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qu : q ≤ 64455031) :
    Covers (B*u*t*s*r*p*q).properDivisors (2*(B*u*t*s*r*p)+146) := by
  have cr := step hs hr (by omega) (step ht hr (by omega) (step hu hr (by omega) (coprime_B hr (by omega))))
  have cp := step hr hp (by omega) (step hs hp (by omega)
    (step ht hp (by omega) (step hu hp (by omega) (coprime_B hp (by omega)))))
  have cq := step hp hq (by omega) (step hr hq (by omega)
    (step hs hq (by omega) (step ht hq (by omega) (step hu hq (by omega) (coprime_B hq (by omega))))))
  have cu := multiply_cover first hu (coprime_B hu ul) (by omega)
  have ct := multiply_cover cu ht (step hu ht (by omega) (coprime_B ht (by omega))) (by omega)
  have cs := step ht hs (by omega) (step hu hs (by omega) (coprime_B hs (by omega)))
  have utlow := Nat.mul_le_mul (Nat.mul_le_mul_left 55900 ul) tl
  have st := multiply_cover ct hs cs (by omega)
  have stlow := Nat.mul_le_mul utlow (show 47 ≤ s by omega)
  have a := multiply_cover st hr cr (by omega)
  have hr₁ := Nat.mul_le_mul stlow (show 49 ≤ r by omega)
  have hr₂ := hr₁.trans (Nat.le_mul_of_pos_right _ hp.pos)
  have c := multiply_cover a hp cp (by omega)
  have d := multiply_cover c hq cq (by omega)
  have hi := Nat.mul_le_mul_left (u*t*s*r*p) (by unfold B; omega : 2*B ≤ 55900*q)
  intro z lo h
  refine d z lo (h.trans ?_)
  apply Nat.add_le_add_right
  convert hi using 1 <;> ring

private def wide : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 291 ≤ n) && wide (n+d) L

private theorem stop_before {A : Finset ℕ} {L : List ℕ} {k n : ℕ}
    (h : Covers A n) (low : ∀ d ∈ A, d < k) (hl : L.Nodup)
    (hd : ∀ d ∈ L, d ∉ A) (hw : wide n L) (hk : k + 291 ≤ n + L.sum) :
    ∃ F ⊆ A ∪ L.toFinset, (∀ d ∈ F, d < k) ∧ Covers F (k+291) := by
  induction L generalizing A n with
  | nil => exact ⟨A, subset_union_left, low, fun z lo hi => h z lo (hi.trans (by simpa using hk))⟩
  | cons d L ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hl
    simp only [wide, Bool.and_eq_true, decide_eq_true_eq] at hw
    by_cases he : d < k
    · have step := h.adjoin (hd d (by simp)) (by omega)
      have nd : ∀ x ∈ insert d A, x < k := by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact he
        · exact low x hx
      have ds : ∀ x ∈ L, x ∉ insert d A := by
        intro x hx hm
        rcases mem_insert.mp hm with rfl|h
        · exact h1 hx
        · exact hd x (List.mem_cons_of_mem _ hx) h
      simpa [add_assoc] using ih step nd h2 ds hw.2 (by simpa [add_assoc] using hk)
    exact ⟨A, subset_union_left, low, fun z lo hi => h z lo (by omega)⟩

private theorem large_residue {k z : ℕ} (ku : k ≤ 55900)
    (kl : 185 < k) (zl : 146 ≤ z) (zu : z < 146+k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ w ∈ T, w = z := by
  obtain ⟨_,hm,dis⟩ := List.nodup_append.mp checked.1
  have hd : ∀ d ∈ more, d ∉ seed.toFinset := fun d hd hs =>
    dis d (List.mem_toFinset.mp hs) d hd rfl
  have low : ∀ x ∈ seed.toFinset, x < k := fun x hx =>
    lt_of_le_of_lt ((show ∀ x ∈ seed.toFinset, x ≤ 185 by decide) x hx) kl
  obtain ⟨F,hF,km,cov⟩ := stop_before seed_cover low hm hd (by decide)
    ((Nat.add_le_add_right ku 291).trans (by decide))
  obtain ⟨T,hT,e⟩ := cov z zl (by omega)
  rw [← List.toFinset_append] at hF
  have hv : ∀ d ∈ T, d ∣ B := fun d h => (checked.2 d (List.mem_toFinset.mp (hF (hT h)))).1
  refine ⟨T,fun d h => Nat.mem_divisors.mpr ⟨hv d h,by decide⟩,?_,e⟩
  intro d h div
  exact (km d (hT h)).not_ge (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (hv d h) (by decide)) div)

private theorem combined {u k z : ℕ} (hu : u.Prime) (ul : 43 ≤ u) (uu : u < 67)
    (ku : k ≤ 1216132) (kl : 185 < k) (zl : 146 ≤ z) (zu : z < 146+k) :
    ∃ T ⊆ (B*u).divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ w ∈ T, w = z := by
  have up := hu.pos
  have bp : 0 < B := by decide
  have sub : B.divisors ⊆ (B*u).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨((Nat.mem_divisors.mp hd).1).trans (dvd_mul_right ..), by positivity⟩
  by_cases low : k ≤ 55900
  · obtain ⟨T,hT,nd,e⟩ := large_residue low kl zl zu
    exact ⟨T,hT.trans sub,nd,e⟩
  have proper : ∀ x ∈ B.properDivisors, x ∣ B := fun _ h => (Nat.mem_properDivisors.mp h).1
  have low_d : ∀ d ∈ B.properDivisors, ¬ k ∣ d := by
    intro d hd dv
    have dp := Nat.pos_of_dvd_of_pos (proper _ hd) bp
    have dl := Nat.le_of_dvd dp dv
    have lt := (Nat.mem_properDivisors.mp hd).2
    obtain ⟨a,ha⟩ := proper d hd
    have two : 2 ≤ a := by
      by_contra! h
      have : d*a ≤ d*1 := Nat.mul_le_mul_left d (by omega)
      omega
    have := Nat.mul_le_mul_left d two
    unfold B at ha
    omega
  have subset : B.properDivisors ⊆ (B*u).divisors := fun d hd => sub (Nat.mem_divisors.mpr ⟨proper d hd, bp.ne'⟩)
  by_cases small : z ≤ 55900
  · obtain ⟨T,hT,e⟩ := first z zl (by omega)
    exact ⟨T,hT.trans subset,fun d hd => low_d _ (hT hd),e⟩
  let b := (z-146)/u
  have b0 : 146 ≤ b := (Nat.le_div_iff_mul_le up).mpr (by omega)
  have bh : b*u ≤ z-146 := Nat.div_mul_le_self _ _
  have h : z-146 < b*u+u := Nat.lt_div_mul_add (a := z-146) up
  have bu : b ≤ 55900 := by have := Nat.mul_le_mul_left b ul; omega
  obtain ⟨T,hT,eT⟩ := first (z-b*u) (by omega) (by omega)
  obtain ⟨U,hU,eU⟩ := first b b0 (by omega)
  have dis := (scaled_disjoint (M:=B) proper hu (coprime_B hu ul)).mono hT (image_mono _ hU)
  refine ⟨T ∪ U.image (· * u),?_,?_,?_⟩
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨extend_scaled proper (dvd_refl _) d ((union_subset_union hT (image_mono _ hU)) hd),by positivity⟩
  · intro d hd dv
    rcases mem_union.mp hd with h | h
    · exact low_d d (hT h) dv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have ap := Nat.pos_of_dvd_of_pos (proper a (hU ha)) bp
    have da : a ≤ b := eU ▸ single_le_sum (f:=fun x => x) (fun _ _ => Nat.zero_le _) ha
    have := Nat.mul_le_mul_right u da
    have := Nat.le_of_dvd (Nat.mul_pos ap up) dv
    omega
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul, eU]; omega
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right up e

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem short_residues : ∀ k ∈ Ico 1 186, ∀ z ∈ range k, ∃ m ∈ range 4,
    possible (seed.filter (fun d => decide (¬k ∣ d))) (z + m*k) = true := by
  decide +kernel

private theorem shift {u k z : ℕ} (hu : u.Prime) (ul : 43 ≤ u) (uu : u < 67) (kp : 0 < k)
    (ku : k ≤ 1216132) (hz : 200000000 < z) :
    ∃ j, 146 ≤ j ∧ j*k ≤ z ∧ ∃ T ⊆ (B*u).divisors, (∀ d ∈ T, ¬ k ∣ d) ∧
      ∑ w ∈ T, w = z - j*k := by
  by_cases big : 185 < k
  · let j := (z-146)/k
    have hj := Nat.div_mul_le_self (z-146) k
    have rlo : 146 ≤ z - j*k := by unfold j; omega
    have rhi : z - j*k < 146+k := by have := Nat.lt_div_mul_add (a := z-146) kp; unfold j; omega
    exact ⟨j,(Nat.le_div_iff_mul_le kp).mpr (by omega), hj.trans (Nat.sub_le ..),
      combined hu ul uu ku big rlo rhi⟩
  obtain ⟨m,hm,w⟩ := short_residues k (mem_Ico.mpr ⟨kp,by omega⟩) (z%k)
    (mem_range.mpr (Nat.mod_lt z kp))
  have ml := mem_range.mp hm
  have hl : 149 ≤ z/k := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have d := Nat.mod_add_div z k
  rw [mul_comm k] at d
  have mlt : m ≤ z/k := by omega
  have tm : (z/k-m)*k = z/k*k-m*k := Nat.sub_mul ..
  have lt := Nat.mul_le_mul_right k mlt
  obtain ⟨T,ht,et⟩ := possible_sound (List.Nodup.filter _ (by decide : seed.Nodup)) w
  refine ⟨z/k-m,by omega,by omega,T,?_,?_,by omega⟩
  · intro d hd
    have div := (by decide : ∀ a ∈ seed, a ∣ B) d (List.mem_filter.mp (List.mem_toFinset.mp (ht hd))).1
    exact Nat.mem_divisors.mpr ⟨div.trans (dvd_mul_right ..), Nat.mul_ne_zero (by decide) hu.ne_zero⟩
  · intro d hd
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (ht hd))).2

private theorem lift_blocks {k u t s r p q : ℕ} (hu : u.Prime) (ul : 43 ≤ u) (uu : u < 67) (ut : u+2 ≤ t)
    (ht : t.Prime) (tl : 45 ≤ t) (tu : t < 10000)
    (hs : s.Prime) (ts : t+2 ≤ s) (su : s < 10000)
    (hr : r.Prime) (sr : s+2 ≤ r) (ru : r < 1000000) (kp : 0 < k)
    (ku : k ≤ 1216132) (hp : p.Prime) (hq : q.Prime)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qu : q ≤ 64455031)
    (z : ℕ) (lo : 146 ≤ z) (hi : z ≤ 2*(B*u*t*s*r*p)*k) :
    ∃ T ⊆ (B*u*t*s*r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have bu := Nat.mul_pos (by decide : 0 < B) hu.pos
  have hm : B*u ∣ B*u*t*s*r*p*q*k := by
    rw [show B*u*t*s*r*p*q*k = B*u*(t*s*r*p*q*k) by ring]; exact dvd_mul_right ..
  have mlt : B*u < B*u*t*s*r*p*q*k :=
    (lt_mul_of_one_lt_right bu ht.one_lt).trans_le
      ((Nat.le_mul_of_pos_right _ hs.pos).trans
      ((Nat.le_mul_of_pos_right _ hr.pos).trans ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp)))))
  have sub : (B*u).divisors ⊆ (B*u*t*s*r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd bu hd').trans_lt mlt⟩
  by_cases hsmall : z ≤ 200000000
  · refine ((triple hu ul uu ut ht tl tu hs ts su).mono ?_) z lo (by omega)
    intro d h
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp h
    have dvu : B*u*t*s ∣ B*u*t*s*r*p*q*k := by
      rw [show B*u*t*s*r*p*q*k = B*u*t*s*(r*p*q*k) by ring]; exact dvd_mul_right ..
    exact Nat.mem_properDivisors.mpr ⟨hd.trans dvu, hl.trans_le (Nat.le_of_dvd (lt_trans bu mlt) dvu)⟩
  obtain ⟨j,yli,jz,T,htsub,hnd,et⟩ := shift hu ul uu kp ku (by omega : 200000000 < z)
  have yhi : j ≤ 2*(B*u*t*s*r*p) := Nat.le_of_mul_le_mul_right (jz.trans hi) kp
  obtain ⟨U,hu,eu⟩ := blocks hu ul uu ut ht tl tu hs ts su hr sr ru hp hq rp pq qu j yli (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    exact hnd _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset (htsub.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dvd, lt⟩ := Nat.mem_properDivisors.mp (hu hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, et]
  · rw [← sum_mul, eu]
    exact Nat.sub_add_cancel jz
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

-- Compare the two proper divisors obtained by reducing the last exponent.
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

private theorem geom_le {p c : ℕ} (cp : c ≤ p) (cp0 : 1 ≤ c) (i : ℕ) :
    geom p i * (c-1) ≤ p^i*c := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, add_mul]
    have h : geom p i * (c-1) ≤ p^(i+1) := ih.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ cp)
    calc
      _ ≤ p^(i+1)*1 + p^(i+1)*(c-1) := Nat.add_le_add_right (by simpa using h) _
      _ = p^(i+1)*c := by rw [← mul_add, show 1+(c-1)=c by omega]

private theorem mul_bound {x n d m y a b c : ℕ} (h : x*d ≤ n*m) (r : y*b ≤ a*c) :
    x*y*(d*b) ≤ n*a*(m*c) := by
  rw [mul_mul_mul_comm x, mul_mul_mul_comm n]
  exact Nat.mul_le_mul h r

private def core (d e f b u t : ℕ) :=
  3^2 * 5 * 37^(d+1) * 41^(e+1) * u^(f+1) * t^(b+1)

private theorem core_pos (d e f b u t : ℕ) (u0 : 0 < u) (t0 : 0 < t) : 0 < core d e f b u t := by
  unfold core; positivity

private theorem core_coprime {u t r : ℕ} (hr : r.Prime) (ul : 43 ≤ u) (ut : u+2 ≤ t) (tr : t < r) (d e f b : ℕ) :
    (core d e f b u t).Coprime r := by
  unfold core
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)]
  repeat' apply And.intro
  all_goals exact (hr.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by first | decide | omega) h; omega)).symm

private theorem core_sigma {d e f b u t : ℕ} (hu : u.Prime) (ul : 43 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t) :
    ∑ x ∈ (core d e f b u t).divisors, x =
      78*geom 37 (d+1)*geom 41 (e+1)*geom u (f+1)*geom t (b+1) := by
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5*37^(d+1)*41^(e+1)*u^(f+1)) (t^(b+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      repeat' apply And.intro
      all_goals exact (ht.coprime_iff_not_dvd.mpr (fun d => by
        have := Nat.le_of_dvd (by first | decide | omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5*37^(d+1)*41^(e+1)) (u^(f+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      repeat' apply And.intro
      all_goals exact (hu.coprime_iff_not_dvd.mpr (fun d => by
        have := Nat.le_of_dvd (by decide) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5*37^(d+1)) (41^(e+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _), Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      decide)]
  rw [Nat.Coprime.sum_divisors_mul ((by decide : Nat.Coprime (3^2*5) 37).pow_right _)]
  rw [geom_eq (by decide : Nat.Prime 37), geom_eq (by decide : Nat.Prime 41), geom_eq hu, geom_eq ht,
    show (∑ x ∈ (3^2*5 : ℕ).divisors, x) = 78 by decide +kernel]

private theorem six {d e f b u t : ℕ} (hu : u.Prime) (ul : 43 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t) :
    6 ∣ ∑ x ∈ (core d e f b u t).divisors, x := by
  rw [core_sigma hu ul ht ut]
  iterate 4 apply dvd_mul_of_dvd_left
  decide

private theorem even_geom {r : ℕ} (hr : r.Prime) (rl : 45 ≤ r) : 2 ∣ geom r (0+1) := by
  obtain ⟨s,es⟩ := hr.odd_of_ne_two (by omega)
  change 2 ∣ 1 + r^1
  rw [pow_one]
  omega

private theorem some_zero {s r p q c h i j : ℕ} (sp : 1 ≤ s) (rp : 1 ≤ r) (pp : 1 ≤ p) (qp : 1 ≤ q)
    (hi : s^c*r^h*p^i*q^j ≤ 1216132) (lo : 1216132 < s*r*p*q) : c = 0 ∨ h = 0 ∨ i = 0 ∨ j = 0 := by
  by_contra! hx
  have hl := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_right sp (by omega : 1 ≤ c)) (Nat.pow_le_pow_right rp (by omega : 1 ≤ h)))
    (Nat.pow_le_pow_right pp (by omega : 1 ≤ i))) (Nat.pow_le_pow_right qp (by omega : 1 ≤ j))
  simp only [pow_one] at hl
  exact lo.not_ge (hl.trans hi)

private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem bounds {u t s r p q k : ℕ} (ul : 43 ≤ u) (ut : u+2 ≤ t)
    (ts : t+2 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q)
    (kp : 0 < k) (small : B*u*t*s*r*p*q*k < 10^21) :
    k ≤ 1216132 ∧ q ≤ 64455031 ∧ t < 10000 ∧ s < 10000 ∧ r < 1000000 := by
  have tl : 45 ≤ t := (Nat.add_le_add_right ul 2).trans ut
  have sl : 47 ≤ s := (Nat.add_le_add_right tl 2).trans ts
  have rl : 49 ≤ r := (Nat.add_le_add_right sl 2).trans sr
  have pl : 51 ≤ p := (Nat.add_le_add_right rl 2).trans rp
  have ql : 53 ≤ q := (Nat.add_le_add_right pl 2).trans pq
  have ts' := (Nat.le_add_right t 2).trans ts
  have sr' := (Nat.le_add_right s 2).trans sr
  have rp' := (Nat.le_add_right r 2).trans rp
  have pq' := (Nat.le_add_right p 2).trans pq
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B ul)
    tl) sl) rl) pl
  have baseSmall := (Nat.le_mul_of_pos_right _ kp).trans_lt small
  have ku : k ≤ 1216132 := by
    by_contra! hk
    exact small.not_ge (le_trans (by decide : 10^21 ≤ B*43*45*47*49*51*53*1216133)
      (Nat.mul_le_mul (Nat.mul_le_mul low ql) hk))
  have qu : q ≤ 64455031 := by
    by_contra! hq
    exact baseSmall.not_ge (le_trans (by decide : 10^21 ≤ B*43*45*47*49*51*64455032)
      (Nat.mul_le_mul low hq))
  have tu : t < 10000 := by
    by_contra! ht
    have hs := ht.trans ts'
    have hr := hs.trans sr'
    have hp := hr.trans rp'
    have bad := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left B ul) ht) hs) hr) hp) (hp.trans pq')
    exact baseSmall.not_ge (le_trans (by decide : 10^21 ≤ B*43*10000*10000*10000*10000*10000) bad)
  have su : s < 10000 := by
    by_contra! hs
    have hr := hs.trans sr'
    have hp := hr.trans rp'
    have bad := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left B ul) tl) hs) hr) hp) (hp.trans pq')
    exact baseSmall.not_ge (le_trans (by decide : 10^21 ≤ B*43*45*10000*10000*10000*10000) bad)
  have ru : r < 1000000 := by
    by_contra! hr
    have hp := hr.trans rp'
    have bad := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left B ul) tl) sl) hr) hp) (hp.trans pq')
    exact baseSmall.not_ge (le_trans (by decide : 10^21 ≤ B*43*45*47*1000000*1000000*1000000) bad)
  exact ⟨ku,qu,tu,su,ru⟩

private theorem tiny {v : ℕ} (h : v < 146) (hm : v % 12 = 6) :
    ∃ T ⊆ B.properDivisors, ∑ x ∈ T, x = v := by
  have cert : ∀ z ∈ range 146, z % 12 = 6 → possible seed z = true := by decide +kernel
  obtain ⟨T,hT,e⟩ := possible_sound (by decide : seed.Nodup) (cert v (mem_range.mpr h) hm)
  refine ⟨T,fun d hd => Nat.mem_properDivisors.mpr ?_,e⟩
  exact checked.2 d (List.mem_append_left _ (List.mem_toFinset.mp (hT hd)))

set_option maxHeartbeats 2000000 in
private theorem not_weird {d e f b u t c s r p q h i j : ℕ}
    (hu : u.Prime) (ul : 43 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t) (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (rp : r+2 ≤ p) (pq : p+2 ≤ q)
    (hs : core d e f b u t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core d e f b u t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ x ∈ (core d e f b u t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) : False := by
  let A := 37^d*41^e*u^f
  let C := s^c*r^h*p^i*q^j
  let D := t^b
  let k := A*C*D
  let n := core d e f b u t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)
  have nk : n = B*u*t*s*r*p*q*k := by unfold n core B k A C D; ring
  have u0 := hu.pos
  have t0 := ht.pos
  have s0 := hs₀.pos
  have r0 := hr.pos
  have p0 := hp.pos
  have q0 := hq.pos
  have ap : 0 < A := by unfold A; positivity
  have cp : 0 < C := by unfold C; positivity
  have dp : 0 < D := by unfold D; positivity
  have kp := Nat.mul_pos (Nat.mul_pos ap cp) dp
  have small : B*u*t*s*r*p*q*k < 10^21 := nk ▸ (show n < 10^21 from hs)
  have tl : 45 ≤ t := by omega
  have rl : 49 ≤ r := by omega
  obtain ⟨ku,qu,tu,su,ru⟩ := bounds ul ut ts sr rp pq kp small
  have cu : C ≤ 1216132 := (Nat.le_mul_of_pos_left C ap).trans
    ((Nat.le_mul_of_pos_right _ dp).trans ku)
  have cc := some_zero s0 r0 p0 q0 cu ((by decide : 1216132 < 47*49*51*53).trans_le
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) rl) (by omega)) (by omega)))
  have cs := core_coprime hs₀ ul ut (by omega) d e f b
  have cr := coprime_step hs₀ hr (by omega) (core_coprime hr ul ut (by omega) d e f b) (c+1)
  have pc := coprime_step hr hp (by omega)
    (coprime_step hs₀ hp (by omega) (core_coprime hp ul ut (by omega) d e f b) (c+1)) (h+1)
  have qc := coprime_step hp hq (by omega) (coprime_step hr hq (by omega)
    (coprime_step hs₀ hq (by omega) (core_coprime hq ul ut (by omega) d e f b) (c+1)) (h+1)) (i+1)
  have uu : u < 67 := by
    by_contra! ge
    have a := mul_bound (by decide : 78*45 ≤ 3^2*5*78)
      (geom_le (by decide : 37 ≤ 37) (by decide) (d+1))
    have l1 := mul_bound a (geom_le (by decide : 41 ≤ 41) (by decide) (e+1))
    have l2 := mul_bound l1 (geom_le ge (by decide) (f+1))
    have l3 := mul_bound l2 (geom_le (by omega : 67 ≤ t) (by decide) (b+1))
    have l4 := mul_bound l3 (geom_le (by omega : 67 ≤ s) (by decide) (c+1))
    have l5 := mul_bound l4 (geom_le (by omega : 67 ≤ r) (by decide) (h+1))
    have l6 := mul_bound l5 (geom_le (by omega : 67 ≤ p) (by decide) (i+1))
    have l7 := mul_bound l6 (geom_le (by omega : 67 ≤ q) (by decide) (j+1))
    have lim : (∑ x ∈ n.divisors, x) * (45*36*40*66*66*66*66*66*66) ≤
        n * (78*37*41*67*67*67*67*67*67) := by
      unfold n
      rw [(qc.pow_right (j+1)).sum_divisors_mul, (pc.pow_right (i+1)).sum_divisors_mul,
        (cr.pow_right (h+1)).sum_divisors_mul, (cs.pow_right (c+1)).sum_divisors_mul,
        geom_eq hr, geom_eq hp, geom_eq hq, geom_eq hs₀, core_sigma hu ul ht ut]
      exact l7
    have ab : 2*n < ∑ x ∈ n.divisors, x := by
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      have : n < ∑ x ∈ n.properDivisors, x := hw.1
      omega
    omega
  have div12 : 12 ∣ ∑ x ∈ n.divisors, x := by
    unfold n
    rw [(qc.pow_right (j+1)).sum_divisors_mul, (pc.pow_right (i+1)).sum_divisors_mul,
      (cr.pow_right (h+1)).sum_divisors_mul, geom_eq hr, geom_eq hp, geom_eq hq,
      mul_assoc, mul_assoc, ← mul_assoc (geom r (h+1))]
    rw [show 12 = 6*2 by decide]
    rw [(cs.pow_right (c+1)).sum_divisors_mul]
    rw [geom_eq hs₀, mul_assoc]
    refine mul_dvd_mul (six hu ul ht ut) ?_
    rcases cc with rfl | tail
    · exact dvd_mul_of_dvd_left (even_geom hs₀ (by omega)) _
    apply dvd_mul_of_dvd_right
    rcases tail with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (even_geom hr (by omega)) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_geom hp (by omega)) _) _
    · exact dvd_mul_of_dvd_right (even_geom hq (by omega)) _
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
    omega
  have high : z+1 ≤ 2*(B*u*t*s*r*p)*k := by
    have maxex := upper (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (core_pos d e f b u t u0 t0) (pow_pos s0 _))
      (pow_pos r0 _)) (pow_pos p0 _)) hq qc hd excess
    unfold k A C D B
    convert maxex using 1
    unfold core; ring
  obtain ⟨T,hT,eT⟩ : ∃ T ⊆ (B*u*t*s*r*p*q*k).properDivisors, ∑ w ∈ T, w = z+1 := by
    by_cases hl : 146 ≤ z+1
    · exact lift_blocks hu ul uu ut ht tl tu hs₀ ts su hr sr ru kp ku hp hq rp pq qu _ hl high
    have odd : Odd n := by
      have huo := hu.odd_of_ne_two (by omega)
      have hto := ht.odd_of_ne_two (by omega)
      have hso := hs₀.odd_of_ne_two (by omega)
      have hro := hr.odd_of_ne_two (by omega)
      have op := hp.odd_of_ne_two (by omega)
      have oq := hq.odd_of_ne_two (by omega)
      unfold n core
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have three : 3 ∣ n := by
      rw [nk]
      exact dvd_trans (by decide : 3 ∣ B) (by simp only [mul_assoc]; exact dvd_mul_right ..)
    have sm : (z+1) % 12 = 6 := by obtain ⟨w,hw⟩ := odd; omega
    have dv : B ∣ B*u*t*s*r*p*q*k := by simp only [mul_assoc]; exact dvd_mul_right ..
    have hn : 0 < B*u*t*s*r*p*q*k := nk ▸ hw.pos
    obtain ⟨T,hT,e⟩ := tiny (by omega : z+1 < 146) sm
    refine ⟨T,?_,e⟩
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp (hT hx)
    exact Nat.mem_properDivisors.mpr ⟨xd.trans dv,xl.trans_le (Nat.le_of_dvd hn dv)⟩
  rw [← nk] at hT
  apply hw.2
  refine ⟨hw.pos,n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,true) :: L) xs) :
    ∃ ys, xs = (p,t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show t = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,false) :: L) xs) :
    ∃ e ys, xs = (p,e+t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : t ≤ i := hf.2.2.1
  exact ⟨i-t, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private def after (ys : List (ℕ × ℕ)) (cutoff : ℕ) :=
  ys.foldr (fun x rest k =>
    k ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) cutoff

private def excludes (zs : List (ℕ × ℕ)) :=
  ((∀ x ∈ zs, x.1.Prime) ∧ zs.Pairwise (fun x y => x.1 < y.1)) →
  let n := (zs.map fun (p,e) => p ^ e).prod
  n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def closes (ss : List (ℕ × ℕ × Bool)) (k a : ℕ) :=
  ∀ xs ys : List (ℕ × ℕ), List.Forall₂ Fits ss xs ∧ after ys k ∧ ys.length = a → excludes (xs ++ ys)

end OMA.OddWeirdSix3741

open OMA.OddWeirdSix3741

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro _
  change closes [(3,2,true),(5,1,true),(37,1,false),(41,1,false)] 43 6
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨u,f⟩,ys,rfl,len₂⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨t,b⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp len₂
  obtain ⟨⟨s,c⟩,ys,rfl,len₀⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨r,h⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₀
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨ul, _, hu, _, hf, ut, _, ht, _, hb, ts, _, hs₀, _, hc, sr, _, hr, _, hh, rp, _, hp, _, hi, pq, _, hq, _, hj, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, hx₂⟩ := fixed_slot hx₁
  obtain ⟨d,_,rfl,hx₃⟩ := free_slot hx₂
  obtain ⟨e,_,rfl,hx₄⟩ := free_slot hx₃
  obtain rfl := List.forall₂_nil_left_iff.mp hx₄
  obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird hu ul ht ut hs₀ ts hr sr hp hq rp pq (d:=d) (e:=e) (f:=f) (b:=b)
    (c:=c) (h:=h) (i:=i) (j:=j) hs hw hd
