import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4: hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1
-- Credit: @para1lel

/-
Write n = M*p*q*r*s*t*k for M = 3²·5·23²·31·37. Proper divisors of M cover
all subset sums in [23,24999977]. Extend the interval through the five
larger primes. To reach 2*n/t, multiply sums by k and fill residues using
unscaled divisors not divisible by k. Only k = 31, 37, 1147 require special
attention. Deficiency bounds the excess by 2*n/t, and 5 has exponent one,
so the only positive excesses below the interval are 6, 12, and 18.
-/

namespace OMA.FiveTail39
open Finset

/-- All sums in the interval from 23 to `n - 23` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 23 ≤ z → z + 23 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 45 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 23 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 46 ≤ m) (hp : 0 < p) (hw : 23 * p + 46 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-23) * p) := by
  intro z lo hi
  by_cases hz : z + 23 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-23)/p) (m-23)
  have yl : 23 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 23 := min_le_right _ _
  have ylo : y * p ≤ z - 23 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 23 ≤ n := by
    unfold y
    rcases le_total ((z-23)/p) (m-23) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-23) hp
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
  | n, d :: L => decide (d + 45 ≤ n) && growth (n+d) L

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

private def seed : List ℕ := [1, 3, 5, 9, 15, 23, 31]

private theorem seed_cover : Covers seed.toFinset 87 := by
  have cert : (List.range 42).all (fun i => possible seed (i+23)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-23) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

private abbrev M : ℕ := 3^2*5*23^2*31*37

private theorem prefix_cover : Covers M.properDivisors 25000000 := by
  let L : List ℕ := [37, 45, 69, 93, 111, 115, 155, 185, 207, 279,
    333, 345, 465, 529, 555, 713, 851, 1035, 1147, 1395,
    1587, 1665, 2139, 2553, 2645, 3441, 3565, 4255, 4761, 5735,
    6417, 7659, 7935, 10323, 10695, 12765, 16399, 17205, 19573, 23805,
    26381, 32085, 38295, 49197, 51615, 58719, 79143, 81995, 97865, 131905,
    147591, 176157, 237429, 245985, 293595, 395715, 606763, 737955, 880785, 1187145,
    1820289, 3033815, 5460867, 9101445]
  have cov := extend_list (L := L) seed_cover (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ds : ∀ d ∈ seed.toFinset ∪ L.toFinset, d ∣ M ∧ d < M := by decide +kernel
  intro z lo hi
  exact (cov.mono (fun d hd => Nat.mem_properDivisors.mpr (ds d hd))) z lo (hi.trans (by decide +kernel))

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_prime {a v p : ℕ} (h : Covers a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (hsize : 23*p + 46 ≤ v) : Covers (a*p).properDivisors (v*p) := by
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

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 39 ≤ p) (ha : 0 < a) (hh : a < 39) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 39 ≤ p) : M.Coprime p := by
  unfold M
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by decide) (by decide)

private theorem blocks {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 39 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (pu : p ≤ 100000) (tu : t ≤ 16000000) :
    Covers (M*p*q*r*s*t).properDivisors (2*M*p*q*r*s+23) := by
  have pl : 39 ≤ p := hl
  have ql := hq.pos
  have rl := hr.pos
  have sl := hs.pos
  have h1 := extend_prime prefix_cover hp (coprime_base hp hl) (by omega)
  have h2 := extend_prime h1 hq ((coprime_base hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)) (by omega)
  have l2 := (Nat.mul_le_mul_left 25000000 pl).trans (Nat.le_mul_of_pos_right _ ql)
  have h3 := extend_prime h2 hr (((coprime_base hr (by omega)).mul_left
    ((Nat.coprime_primes hp hr).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hr).mpr qr.ne)) (by omega)
  have l3 := l2.trans (Nat.le_mul_of_pos_right _ rl)
  have h4 := extend_prime h3 hs ((((coprime_base hs (by omega)).mul_left
    ((Nat.coprime_primes hp hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hs).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr hs).mpr rs.ne)) (by omega)
  have l4 := l3.trans (Nat.le_mul_of_pos_right _ sl)
  have h5 := extend_prime h4 ht (((((coprime_base ht (by omega)).mul_left
    ((Nat.coprime_primes hp ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr ht).mpr (by omega))).mul_left
    ((Nat.coprime_primes hs ht).mpr st.ne)) (by omega)
  have big : 2*M+23 ≤ 25000000*t := by change 2*27304335+23 ≤ _; omega
  have low : 0 < p*q*r*s := by positivity
  intro z lo hi
  refine h5 z lo (hi.trans ?_)
  calc
    2*M*p*q*r*s+23 ≤ (2*M+23)*(p*q*r*s) := by nlinarith only [low]
    _ ≤ (25000000*t)*(p*q*r*s) := Nat.mul_le_mul_right _ big
    _ = 25000000*p*q*r*s*t := by ring

private theorem residue {k z : ℕ} (hk : k.Coprime 23805) (hne : k ≠ 1) (hu : k ≤ 406000)
    (zl : 35 ≤ z) (zu : z < 35 + k) :
    ∃ T ⊆ M.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  by_cases hd : k ∣ M
  · have div := hk.dvd_of_dvd_mul_left (show k ∣ 23805 * 1147 from hd)
    have lim := Nat.le_of_dvd (by decide : 0 < 1147) div
    have tab : ∀ i ∈ range 1148, i ∣ 1147 → i ≠ 1 → i = 31 ∨ i = 37 ∨ i = 1147 := by decide +kernel
    rcases tab k (mem_range.mpr (by omega)) div hne with rfl | rfl | rfl
    · let L : List ℕ := [1, 3, 5, 9, 15, 23, 37, 45]
      have cert : (List.range 31).all (fun i => possible L (i+35)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-35) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have ds : ∀ x ∈ L.toFinset, (x ∣ M ∧ x < M) ∧ ¬ 31 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_properDivisors.mpr (ds x (ht h)).1,
        fun x h => (ds x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 9, 15, 23, 31, 45, 69]
      have cert : (List.range 37).all (fun i => possible L (i+35)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-35) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have ds : ∀ x ∈ L.toFinset, (x ∣ M ∧ x < M) ∧ ¬ 37 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_properDivisors.mpr (ds x (ht h)).1,
        fun x h => (ds x (ht h)).2, e⟩
    let L : List ℕ := [37, 45, 69, 93, 111, 115, 155, 185, 207, 279]
    have cov := extend_list (L := L) seed_cover (by decide) (by decide) (by decide)
    have d : ∀ x ∈ seed.toFinset ∪ L.toFinset, (x ∣ M ∧ x < M) ∧ ¬ 1147 ∣ x := by decide +kernel
    obtain ⟨T, ht, e⟩ := cov z (by omega) (le_trans (by omega : z + 23 ≤ 1204) (by decide))
    exact ⟨T, fun x h => Nat.mem_properDivisors.mpr (d x (ht h)).1,
      fun x h => (d x (ht h)).2, e⟩
  obtain ⟨T, ht, e⟩ := prefix_cover z (by omega) (by omega)
  exact ⟨T, ht, fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k p q r s t : ℕ} (kp : 0 < k)
    (ku : k ≤ 406000) (ck : k.Coprime 23805) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 39 ≤ p) (pq : p < q) (qr : q < r)
    (rs : r < s) (st : s < t) (pu : p ≤ 100000) (tu : t ≤ 16000000)
    (z : ℕ) (lo : 23 ≤ z) (hi : z ≤ 2*M*p*q*r*s*k) :
    ∃ T ⊆ (M*p*q*r*s*t*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks hp hq hr hs ht hl pq qr rs st pu tu
  by_cases hone : k = 1
  · subst k
    rw [mul_one] at hi ⊢
    exact block z lo (by omega)
  have sub : M.properDivisors ⊆ (M*p*q*r*s*t*k).properDivisors := by
    have dt : M ∣ M*p*q*r*s*t*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _) _
    intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
    have posM : 0 < M := by decide
    have := hp.pos; have := hq.pos; have := hr.pos; have := hs.pos; have := ht.pos
    exact Nat.mem_properDivisors.mpr ⟨dvd.trans dt, lt.trans_le (Nat.le_of_dvd (by positivity) dt)⟩
  by_cases hsmall : z + 23 ≤ 25000000
  · exact (prefix_cover.mono sub) z lo hsmall
  let y := (z-35)/k
  have yli : 23 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have yhi : y ≤ 2*M*p*q*r*s := Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self (z-35) k).trans (by omega)) kp
  have rlo : 35 ≤ z - y*k := by have := Nat.div_mul_le_self (z-35) k; unfold y; omega
  have rhi : z - y*k < 35+k := by have := Nat.lt_div_mul_add (a := z-35) kp; unfold y; omega
  obtain ⟨T, ht, hnd, et⟩ := residue ck hone ku rlo rhi
  obtain ⟨U, hu, eu⟩ := block y yli (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    exact hnd _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset (ht.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dvd, lt⟩ := Nat.mem_properDivisors.mp (hu hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, et]
  · rw [← sum_mul, eu]; omega
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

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
  rw [(hc.pow_right j).sum_divisors_mul, Nat.sum_divisors_prime_pow hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, Nat.sum_divisors_prime_pow hq, sum_range_succ, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega

private theorem sigma_six {u : ℕ} (hc : Nat.Coprime 5 u) : 6 ∣ ∑ x ∈ (5*u).divisors, x := by
  rw [hc.sum_divisors_mul, show ∑ x ∈ Nat.divisors 5, x = 6 by decide]
  exact dvd_mul_right ..

private theorem finish {n p q r s t k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hl : 39 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (kp : 0 < k) (ck : k.Coprime 23805) (nk : n = M*p*q*r*s*t*k) (sz : n < 10^21) (hw : n.Weird)
    (h6 : 6 ∣ ∑ x ∈ n.divisors, x)
    (up : ∀ z : ℕ, (∑ x ∈ n.divisors, x) = 2*n+z → z*t ≤ 2*n) : False := by
  have bound := sz
  rw [nk] at bound
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (le_refl M) hl) (by omega : 39 ≤ q)) (by omega : 39 ≤ r)) (by omega : 39 ≤ s)
  have tu : t ≤ 16000000 := by
    have := (Nat.mul_le_mul_right t low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 27304335*39*39*39*39*t < 10^21 at this
    omega
  have ku : k ≤ 406000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low (by omega : 39 ≤ t))).trans_lt bound
    change 27304335*39*39*39*39*39*k < 10^21 at this
    omega
  have pu : p ≤ 100000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl M) (by omega : 100000 ≤ p)) (by omega : 100000 ≤ q)) (by omega : 100000 ≤ r))
      (by omega : 100000 ≤ s)) (by omega : 100000 ≤ t)).trans_lt
      ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have nlo : M ≤ n := by
    rw [nk]
    exact ((Nat.le_mul_of_pos_right _ hp.pos).trans ((Nat.le_mul_of_pos_right _ hq.pos).trans
      ((Nat.le_mul_of_pos_right _ hr.pos).trans ((Nat.le_mul_of_pos_right _ hs.pos).trans
      ((Nat.le_mul_of_pos_right _ ht.pos).trans (Nat.le_mul_of_pos_right _ kp))))))
  have md : M ∣ n := by
    rw [nk]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _) _
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases lo : 23 ≤ z+1
    · have hi : z+1 ≤ 2*M*p*q*r*s*k := by
        apply Nat.le_of_mul_le_mul_right _ ht.pos
        refine (up _ excess).trans ?_
        rw [nk]; exact le_of_eq (by ring)
      rw [nk]
      exact lift_blocks kp ku ck hp hq hr hs ht hl pq qr rs st pu tu (z+1) lo hi
    have div : 3 ∣ n := (by decide : 3 ∣ M).trans md
    have sub : ({1,3,5,9,15} : Finset ℕ) ⊆ n.properDivisors := by
      intro d hd
      have mem := (by decide : ∀ a ∈ ({1,3,5,9,15} : Finset ℕ), a ∣ M ∧ a < M) d hd
      exact Nat.mem_properDivisors.mpr ⟨mem.1.trans md, mem.2.trans_le nlo⟩
    rcases (by omega : z+1 = 6 ∨ z+1 = 12 ∨ z+1 = 18) with eq|eq|eq
    · exact ⟨{1,5}, Subset.trans (by decide) sub, by rw [eq]; decide⟩
    · exact ⟨{3,9}, Subset.trans (by decide) sub, by rw [eq]; decide⟩
    · exact ⟨{3,15}, Subset.trans (by decide) sub, by rw [eq]; decide⟩
  obtain ⟨T,hT,he⟩ := repr
  apply hw.2
  refine ⟨(show 0 < M by decide).trans_le nlo, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private theorem not_weird {d e p q r s t i j l a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hl : 39 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    let n := 3^2*5*23^2*31^(d+1)*37^(e+1)*p^(i+1)*q^(j+1)*r^(l+1)*s^(a+1)*t^(b+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  have sl := hs.pos
  have tl := ht.pos
  let k := 31^d*37^e*p^i*q^j*r^l*s^a*t^b
  have kp : 0 < k := by unfold k; positivity
  have nk : n = M*p*q*r*s*t*k := by
    unfold n M k
    rw [pow_succ 31, pow_succ 37, pow_succ p, pow_succ q, pow_succ r, pow_succ s, pow_succ t]
    ring
  have ck : k.Coprime 23805 := by
    have aux : ∀ x : ℕ, x.Prime → 39 ≤ x → x.Coprime 23805 := by
      intro x hx lo
      change x.Coprime (3^2*5*23^2)
      simp only [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      exact ⟨⟨(small_coprime hx lo (by decide) (by decide)).symm,
        (small_coprime hx lo (by decide) (by decide)).symm⟩,
        (small_coprime hx lo (by decide) (by decide)).symm⟩
    unfold k
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨(by decide : Nat.Coprime 31 23805).pow_left _,
      (by decide : Nat.Coprime 37 23805).pow_left _⟩, (aux p hp hl).pow_left _⟩,
      (aux q hq (by omega)).pow_left _⟩, (aux r hr (by omega)).pow_left _⟩,
      (aux s hs (by omega)).pow_left _⟩, (aux t ht (by omega)).pow_left _⟩
  refine finish hp hq hr hs ht hl pq qr rs st kp ck nk sz hw ?_ ?_
  · have cp : Nat.Coprime 5 (3^2*23^2*31^(d+1)*37^(e+1)*p^(i+1)*q^(j+1)*r^(l+1)*s^(a+1)*t^(b+1)) := by
      simp only [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩,
        small_coprime hp hl (by decide) (by decide)⟩,
        small_coprime hq (by omega) (by decide) (by decide)⟩,
        small_coprime hr (by omega) (by decide) (by decide)⟩,
        small_coprime hs (by omega) (by decide) (by decide)⟩,
        small_coprime ht (by omega) (by decide) (by decide)⟩
    have e : n = 5*(3^2*23^2*31^(d+1)*37^(e+1)*p^(i+1)*q^(j+1)*r^(l+1)*s^(a+1)*t^(b+1)) := by
      unfold n; ring
    rw [e]
    exact sigma_six cp
  intro z hz
  let u := 3^2*5*23^2*31^(d+1)*37^(e+1)*p^(i+1)*q^(j+1)*r^(l+1)*s^(a+1)
  have hu : 0 < u := by unfold u; positivity
  have cp : u.Coprime t := by
    have base := coprime_base ht (by omega)
    unfold u
    unfold M at base
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)] at base ⊢
    exact ⟨⟨⟨⟨base, (Nat.coprime_primes hp ht).mpr (by omega)⟩,
      (Nat.coprime_primes hq ht).mpr (by omega)⟩,
      (Nat.coprime_primes hr ht).mpr (by omega)⟩, (Nat.coprime_primes hs ht).mpr st.ne⟩
  have bound := Nat.mul_le_mul_right t (upper (j := b) hu ht cp hd hz)
  change z*t ≤ 2*(u*t^(b+1))
  rw [pow_succ, ← mul_assoc, ← mul_assoc]
  exact bound

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p v : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,v,true) :: L) xs) :
    ∃ ys, xs = (p,v) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show v = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,1,false) :: L) xs) :
    ∃ e ys, xs = (p,e+1) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : 1 ≤ i := hf.2.2.1
  exact ⟨i-1, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

end OMA.FiveTail39

open OMA.FiveTail39

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro xs ys hfit _
  obtain ⟨hx,hy,hlen⟩ := hfit
  obtain ⟨⟨p,i⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨r,l⟩,⟨s,a⟩,⟨t,b⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp₀, _, hp, _, hi, hpq, _, hq, _, hj, hqr, _, hr, _, hl,
    hrs, _, hs, _, ha, hst, _, ht, _, hb, _⟩ := hy
  obtain ⟨_, rfl, h₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, h₂⟩ := fixed_slot h₁
  obtain ⟨_, rfl, h₃⟩ := fixed_slot h₂
  obtain ⟨d, _, rfl, h₄⟩ := free_slot h₃
  obtain ⟨e, _, rfl, h₅⟩ := free_slot h₄
  obtain rfl := List.forall₂_nil_left_iff.mp h₅
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc]
  exact not_weird (d := d) (e := e) (i := i) (j := j) (l := l) (a := a) (b := b)
    hp hq hr hs ht hp₀ (by omega) (by omega) (by omega) (by omega)
