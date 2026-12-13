import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1
-- Credit: @para1lel

/-
Both branches have the form n = M*p*q*r*s*t*u*k, where M = 3^4*5*13*61,
the six increasing primes start at 157 or higher, and k accounts for all
extra powers. Extend an interval of subset sums through the six primes.
It reaches 2*n/u directly for k ≤ 61. For larger k, the size bound and
coprimality imply that k cannot divide M, so we can combine a k-scaled
interval with the original divisors of M. The excess is at most 2*n/u
and divisible by six. Below the interval only 6 = 1 + 5 needs a witness.
-/

namespace OMA.Tail157
open Finset

/-- All sums in the interval from 12 to `n - 12` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 12 ≤ z → z + 12 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 23 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 12 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 24 ≤ m) (hp : 0 < p) (hw : 12 * p + 24 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-12) * p) := by
  intro z lo hi
  by_cases hz : z + 12 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-12)/p) (m-12)
  have yl : 12 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 12 := min_le_right _ _
  have ylo : y * p ≤ z - 12 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 12 ≤ n := by
    unfold y
    rcases le_total ((z-12)/p) (m-12) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-12) hp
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
  | n, d :: L => decide (d + 23 ≤ n) && growth (n+d) L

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

private def seed : List ℕ := [1, 3, 5, 9, 13, 15, 27]

private theorem seed_cover : Covers seed.toFinset 73 := by
  have cert : (List.range 50).all (fun i => possible seed (i+12)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-12) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

private abbrev M : ℕ := 3^4*5*13*61

private theorem prefix_cover : Covers M.properDivisors 300000 := by
  let L : List ℕ := [39, 45, 61, 65, 81, 117, 135, 183, 195, 305, 351,
    405, 549, 585, 793, 915, 1053, 1647, 1755, 2379, 2745, 3965,
    4941, 5265, 7137, 8235, 11895, 21411, 24705, 35685, 64233, 107055]
  have cov := extend_list (L := L) seed_cover (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ds : ∀ d ∈ seed.toFinset ∪ L.toFinset, d ∣ M ∧ d < M := by decide +kernel
  intro z lo hi
  exact (cov.mono (fun d hd => Nat.mem_properDivisors.mpr (ds d hd))) z lo (hi.trans (by decide +kernel))

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (h : ¬ p ∣ a) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact h ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_prime {a v p : ℕ} (h : Covers a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (hsize : 12*p + 24 ≤ v) : Covers (a*p).properDivisors (v*p) := by
  have dvd : ∀ d ∈ a.properDivisors, d ∣ a := fun _ x => (Nat.mem_properDivisors.mp x).1
  have h' := h.scale h (by omega) hp.pos hsize (scaled_disjoint dvd (hp.coprime_iff_not_dvd.mp hc.symm))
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

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 157 ≤ p) (ha : 0 < a) (hh : a < 157) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 157 ≤ p) : M.Coprime p := by
  unfold M
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by decide) (by decide)

private theorem blocks {p q r s t u : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hu : u.Prime) (hl : 157 ≤ p) (pq : p < q) (qr : q < r)
    (rs : r < s) (st : s < t) (tu : t < u) (pu : p ≤ 1000) (uu : u ≤ 33000) :
    Covers (M*p*q*r*s*t*u).properDivisors (2*M*p*q*r*s*t*61+12) := by
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  have sl := hs.pos
  have tl := ht.pos
  have l1 := Nat.mul_le_mul_left 300000 hl
  have h1 := extend_prime prefix_cover hp (coprime_base hp hl) (by omega)
  have h2 := extend_prime h1 hq ((coprime_base hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)) (by omega)
  have l2 := l1.trans (Nat.le_mul_of_pos_right _ ql)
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
  have l5 := l4.trans (Nat.le_mul_of_pos_right _ tl)
  have h6 := extend_prime h5 hu ((((((coprime_base hu (by omega)).mul_left
    ((Nat.coprime_primes hp hu).mpr (by omega))).mul_left
    ((Nat.coprime_primes hq hu).mpr (by omega))).mul_left
    ((Nat.coprime_primes hr hu).mpr (by omega))).mul_left
    ((Nat.coprime_primes hs hu).mpr (by omega))).mul_left
    ((Nat.coprime_primes ht hu).mpr tu.ne)) (by omega)
  have big : 2*M*61+12 ≤ 300000*u := by change 2*321165*61+12 ≤ _; omega
  have low : 0 < p*q*r*s*t := by positivity
  intro z lo hi
  refine h6 z lo (hi.trans ?_)
  calc
    2*M*p*q*r*s*t*61+12 ≤ (2*M*61+12)*(p*q*r*s*t) := by nlinarith only [low]
    _ ≤ (300000*u)*(p*q*r*s*t) := Nat.mul_le_mul_right _ big
    _ = 300000*p*q*r*s*t*u := by ring

private theorem scale_blocks {a b k : ℕ} (kp : 0 < k) (ku : k ≤ 210) (ck : k.Coprime 405)
    (dv : M ∣ a) (ap : 0 < a) (bp : 0 < b)
    (block : Covers a.properDivisors (b*61+12)) (z : ℕ) (lo : 12 ≤ z) (hi : z ≤ b*k) :
    ∃ T ⊆ (a*k).properDivisors, ∑ x ∈ T, x = z := by
  have sub : a.properDivisors ⊆ (a*k).properDivisors := by
    intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dvd _, lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases low : k ≤ 61
  · have := Nat.mul_le_mul_left b low
    exact block.mono sub z lo (by omega)
  have hnd : ¬ k ∣ M := by
    intro d
    have e := ck.dvd_of_dvd_mul_left (show k ∣ 405*793 from d)
    have tab : ∀ i ∈ range 211, i ∣ 793 → i ≤ 61 := by decide +kernel
    exact low (tab k (mem_range.mpr (by omega)) e)
  have dis : Disjoint M.properDivisors (a.properDivisors.image (· * k)) :=
    scaled_disjoint (fun _ h => (Nat.mem_properDivisors.mp h).1) hnd
  have cov := prefix_cover.scale block (by omega) kp (by omega) dis
  refine cov.mono ?_ z lo ?_
  · intro d hd
    rcases mem_union.mp hd with h | h
    · obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp h
      exact sub (Nat.mem_properDivisors.mpr ⟨dvd.trans dv, lt.trans_le (Nat.le_of_dvd ap dv)⟩)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [Nat.add_sub_cancel]
  have := Nat.mul_le_mul_right k (show b ≤ b*61 by omega)
  omega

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

private theorem finish {n p q r s t u k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (hl : 157 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (kp : 0 < k) (ck : k.Coprime 405) (nk : n = M*p*q*r*s*t*u*k) (sz : n < 10^21) (hw : n.Weird)
    (up : ∀ z : ℕ, (∑ x ∈ n.divisors, x) = 2*n+z → z*u ≤ 2*n) : False := by
  have bound := sz
  rw [nk] at bound
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (le_refl M) hl) (by omega : 157 ≤ q)) (by omega : 157 ≤ r)) (by omega : 157 ≤ s)) (by omega : 157 ≤ t)
  have uu : u ≤ 33000 := by
    have := (Nat.mul_le_mul_right u low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 321165*157*157*157*157*157*u < 10^21 at this
    omega
  have ku : k ≤ 210 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low (by omega : 157 ≤ u))).trans_lt bound
    change 321165*157*157*157*157*157*157*k < 10^21 at this
    omega
  have pu : p ≤ 1000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl M) (by omega : 1000 ≤ p)) (by omega : 1000 ≤ q)) (by omega : 1000 ≤ r))
      (by omega : 1000 ≤ s)) (by omega : 1000 ≤ t)) (by omega : 1000 ≤ u)).trans_lt
      ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have md : M ∣ M*p*q*r*s*t*u := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _) _
  have dn : M ∣ n := by rw [nk]; exact dvd_mul_of_dvd_left md _
  have mp : 0 < M := by decide
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  have sl := hs.pos
  have tl := ht.pos
  have ul := hu.pos
  have np : 0 < n := by rw [nk]; positivity
  have nlo := Nat.le_of_dvd np dn
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases lo : 12 ≤ z+1
    · have hi : z+1 ≤ 2*M*p*q*r*s*t*k := by
        apply Nat.le_of_mul_le_mul_right _ hu.pos
        refine (up _ excess).trans ?_
        rw [nk]; exact le_of_eq (by ring)
      rw [nk]
      have cov := blocks hp hq hr hs ht hu hl pq qr rs st tu pu uu
      exact scale_blocks kp ku ck md (by positivity) (by positivity) cov (z+1) lo hi
    have h6 : 6 ∣ ∑ x ∈ n.divisors, x := by
      have e : n = 5*(3^4*13*61*p*q*r*s*t*u*k) := by rw [nk]; unfold M; ring
      rw [e]
      apply sigma_six
      have cf := (Nat.coprime_mul_iff_right.mp (show k.Coprime (81*5) from ck)).2.symm
      simp only [Nat.coprime_mul_iff_right]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩,
        small_coprime hp hl (by decide) (by decide)⟩,
        small_coprime hq (by omega) (by decide) (by decide)⟩,
        small_coprime hr (by omega) (by decide) (by decide)⟩,
        small_coprime hs (by omega) (by decide) (by decide)⟩,
        small_coprime ht (by omega) (by decide) (by decide)⟩,
        small_coprime hu (by omega) (by decide) (by decide)⟩, cf⟩
    have div : 3 ∣ n := (by decide : 3 ∣ M).trans dn
    have eq : z+1 = 6 := by omega
    refine ⟨{1,5}, ?_, ?_⟩
    · intro d hd
      have mem : d ∣ M ∧ d < M := (by decide : ∀ a ∈ ({1,5} : Finset ℕ), a ∣ M ∧ a < M) d hd
      exact Nat.mem_properDivisors.mpr ⟨mem.1.trans dn, mem.2.trans_le nlo⟩
    · rw [eq]; decide
  obtain ⟨T,hT,he⟩ := repr
  apply hw.2
  refine ⟨np, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private theorem not_weird {d e p q r s t u i j l a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (hl : 157 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u) :
    let n := 3^4*5*13^(d+1)*61^(e+1)*p^(i+1)*q^(j+1)*r^(l+1)*s^(a+1)*t^(b+1)*u^(c+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  have sl := hs.pos
  have tl := ht.pos
  have ul := hu.pos
  let k := 13^d*61^e*p^i*q^j*r^l*s^a*t^b*u^c
  have kp : 0 < k := by unfold k; positivity
  have nk : n = M*p*q*r*s*t*u*k := by
    unfold n M k
    rw [pow_succ 13, pow_succ 61, pow_succ p, pow_succ q, pow_succ r, pow_succ s, pow_succ t, pow_succ u]
    ring
  have ck : k.Coprime 405 := by
    have aux : ∀ x : ℕ, x.Prime → 157 ≤ x → x.Coprime 405 := by
      intro x hx lo
      change x.Coprime (81*5)
      exact (Nat.Coprime.mul_right (small_coprime hx lo (by decide) (by decide)).symm
        (small_coprime hx lo (by decide) (by decide)).symm)
    unfold k
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨⟨(by decide : Nat.Coprime 13 405).pow_left _,
      (by decide : Nat.Coprime 61 405).pow_left _⟩, (aux p hp hl).pow_left _⟩,
      (aux q hq (by omega)).pow_left _⟩, (aux r hr (by omega)).pow_left _⟩,
      (aux s hs (by omega)).pow_left _⟩, (aux t ht (by omega)).pow_left _⟩, (aux u hu (by omega)).pow_left _⟩
  refine finish hp hq hr hs ht hu hl pq qr rs st tu kp ck nk sz hw ?_
  intro z hz
  let v := 3^4*5*13^(d+1)*61^(e+1)*p^(i+1)*q^(j+1)*r^(l+1)*s^(a+1)*t^(b+1)
  have hv : 0 < v := by unfold v; positivity
  have cp : v.Coprime u := by
    have base := coprime_base hu (by omega)
    unfold v
    unfold M at base
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)] at base ⊢
    exact ⟨⟨⟨⟨⟨base, (Nat.coprime_primes hp hu).mpr (by omega)⟩,
      (Nat.coprime_primes hq hu).mpr (by omega)⟩, (Nat.coprime_primes hr hu).mpr (by omega)⟩,
      (Nat.coprime_primes hs hu).mpr (by omega)⟩, (Nat.coprime_primes ht hu).mpr tu.ne⟩
  have bound := Nat.mul_le_mul_right u (upper (j := c) hv hu cp hd hz)
  change z*u ≤ 2*(v*u^(c+1))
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

private theorem remaining {d e p i cut : ℕ} (hp : p.Prime) (hp₀ : 157 ≤ p) (hc : p < cut)
    (ys : List (ℕ × ℕ)) (hlen : ys.length = 5)
    (hy : ys.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧
        0 < x.2 ∧ rest (x.1 + 2)) (fun _ : ℕ => True) cut) :
    let n := (([(3,4), (5,1), (13,d+1), (61,e+1), (p,i+1)] ++ ys).map fun (q,j) => q^j).prod
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  obtain ⟨⟨q,j⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨r,l⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨s,a⟩,⟨t,b⟩,⟨u,c⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hq₀, _, hq, _, hj, hqr, _, hr, _, hl,
    hrs, _, hs, _, ha, hst, _, ht, _, hb, htu, _, hu, _, hi, _⟩ := hy
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc]
  exact not_weird (d := d) (e := e) (i := i) (j := j) (l := l) (a := a) (b := b) (c := c)
    hp hq hr hs ht hu hp₀ (by omega) (by omega) (by omega) (by omega) (by omega)

end OMA.Tail157

open OMA.Tail157

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  constructor
  all_goals
    intro xs ys hfit _
    obtain ⟨hx,hy,hlen⟩ := hfit
    obtain ⟨_, rfl, h₁⟩ := fixed_slot hx
    obtain ⟨_, rfl, h₂⟩ := fixed_slot h₁
    obtain ⟨d, _, rfl, h₃⟩ := free_slot h₂
    obtain ⟨e, _, rfl, h₄⟩ := free_slot h₃
  · obtain rfl := List.forall₂_nil_left_iff.mp h₄
    obtain ⟨⟨p,i⟩,ys₅,rfl,len₅⟩ := List.length_eq_succ_iff.mp hlen
    obtain ⟨hp₀, _, hp, _, hi, tail⟩ := hy
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact remaining (d := d) (e := e) (i := i) (cut := p+2) (p := p) hp (by omega) (by omega) ys₅ len₅ tail
  · obtain ⟨_, rfl, h₅⟩ := fixed_slot h₄
    obtain rfl := List.forall₂_nil_left_iff.mp h₅
    exact remaining (d := d) (e := e) (i := 0) (cut := 165) (p := 157)
      (by decide +kernel) (by decide) (by decide) ys hlen hy
