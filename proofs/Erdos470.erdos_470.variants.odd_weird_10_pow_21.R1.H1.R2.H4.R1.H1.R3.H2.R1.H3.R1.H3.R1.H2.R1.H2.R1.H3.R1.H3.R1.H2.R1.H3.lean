import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1
-- Credit: @para1lel

/-
Let n = M*p*q*r*s*t*k, M = 63*11*23*29 and p = 101 or 103. The remaining
primes exceed p, and k consists of extra powers. Divisors of M cover an
interval of subset sums from 7. Extend it through the five primes and
use unscaled residues to lift through k. Deficiency bounds the excess
by 2*n/t. The gcd of twice the raised prefix with its divisor sum rules
out positive excesses below 7, apart from one exponent pattern. In that
pattern, excess 6 would force the four-prime tail product into a residue
class whose least nonnegative member already exceeds the size bound.
-/

namespace OMA.Pair101
open Finset

/-- All sums in the interval from 7 to `n - 7` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 7 ≤ z → z + 7 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 13 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 7 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 14 ≤ m) (hp : 0 < p) (hw : 7 * p + 14 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-7) * p) := by
  intro z lo hi
  by_cases hz : z + 7 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-7)/p) (m-7)
  have yl : 7 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 7 := min_le_right _ _
  have ylo : y * p ≤ z - 7 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 7 ≤ n := by
    unfold y
    rcases le_total ((z-7)/p) (m-7) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-7) hp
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
  | n, d :: L => decide (d + 13 ≤ n) && growth (n+d) L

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

private abbrev M : ℕ := 63*11*23*29

private def seed : List ℕ := [1, 3, 7, 9, 11, 21, 23]

private theorem seed_cover : Covers seed.toFinset 75 := by
  have cert : (List.range 62).all (fun i => possible seed (i+7)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-7) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

private def A : List ℕ := [29, 33, 63, 69, 77, 87, 99, 161, 203, 207, 231]

private def B : List ℕ := A ++ [253, 261, 319, 483, 609, 667, 693, 759, 957, 1449]

private theorem prefix_cover : Covers M.properDivisors 430000 := by
  let L := B ++ [1771, 1827, 2001, 2233, 2277, 2871, 4669, 5313, 6003,
    6699, 7337, 14007, 15939, 20097, 22011, 42021, 51359, 66033, 154077]
  have cov := extend_list (L := L) seed_cover (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ds : ∀ d ∈ seed.toFinset ∪ L.toFinset, d ∣ M ∧ d < M := by decide +kernel
  intro z lo hi
  exact (cov.mono (fun d hd => Nat.mem_properDivisors.mpr (ds d hd))) z lo (hi.trans (by decide +kernel))

private theorem residue {k w : ℕ} (ck : k.Coprime 63) (ku : k ≤ 191000) (kl : 29 < k)
    (lo : 7 ≤ w) (hi : w ≤ k+6) :
    ∃ T ⊆ M.properDivisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = w := by
  by_cases hd : k ∣ M
  · have dvd := ck.dvd_of_dvd_mul_left (show k ∣ 63*7337 from hd)
    by_cases h : k < 1450
    · have tab : ∀ i ∈ range 1450, i ∣ 7337 → i ≤ 29 ∨ 253 ≤ i ∧ i ≤ 667 := by decide +kernel
      have lim := tab k (mem_range.mpr h) dvd
      have ds : ∀ d ∈ seed.toFinset ∪ A.toFinset, d ∣ M ∧ 0 < d ∧ d < 253 := by decide +kernel
      have cov := extend_list (L := A) seed_cover (by decide) (by decide) (by decide)
      obtain ⟨T,hT,e⟩ := cov w lo ((by omega : w+7 ≤ 680).trans (by decide))
      refine ⟨T,fun d h => Nat.mem_properDivisors.mpr ⟨(ds d (hT h)).1,
        (ds d (hT h)).2.2.trans (by decide)⟩,?_,e⟩
      intro d hm div
      obtain ⟨_,dp,dl⟩ := ds d (hT hm)
      have := Nat.le_of_dvd dp div
      omega
    have lim := Nat.le_of_dvd (by decide : 0 < 7337) dvd
    have ds : ∀ d ∈ seed.toFinset ∪ B.toFinset, d ∣ M ∧ 0 < d ∧ d < 1450 := by decide +kernel
    have cov := extend_list (L := B) seed_cover (by decide) (by decide) (by decide)
    obtain ⟨T,hT,e⟩ := cov w lo ((by omega : w+7 ≤ 7350).trans (by decide))
    refine ⟨T,fun d h => Nat.mem_properDivisors.mpr ⟨(ds d (hT h)).1,
      (ds d (hT h)).2.2.trans (by decide)⟩,?_,e⟩
    intro d hm div
    obtain ⟨_,dp,dl⟩ := ds d (hT hm)
    have := Nat.le_of_dvd dp div
    omega
  obtain ⟨T,hT,e⟩ := prefix_cover w lo (by omega)
  exact ⟨T,hT,fun d h div => hd (div.trans (Nat.mem_properDivisors.mp (hT h)).1),e⟩

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_prime {a v p : ℕ} (h : Covers a.properDivisors v) (hp : p.Prime)
    (hc : a.Coprime p) (hsize : 7*p + 14 ≤ v) : Covers (a*p).properDivisors (v*p) := by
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

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : 101 ≤ p) (ha : 0 < a) (hh : a < 101) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm

private theorem coprime_base {p : ℕ} (hp : p.Prime) (hl : 101 ≤ p) : M.Coprime p := by
  unfold M
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact small_coprime hp hl (by decide) (by decide)

private theorem blocks {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hl : 101 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (tu : t ≤ 20000000) (pu : p ≤ 103) (qu : q ≤ 10000) :
    Covers (M*p*q*r*s*t).properDivisors (2*M*p*q*r*s*29+7) := by
  have pl := hp.pos
  have ql := hq.pos
  have rl := hr.pos
  have sl := hs.pos
  have h1 := extend_prime prefix_cover hp (coprime_base hp hl) (by omega)
  have h2 := extend_prime h1 hq ((coprime_base hq (by omega)).mul_left
    ((Nat.coprime_primes hp hq).mpr pq.ne)) (by omega)
  have l2 := Nat.mul_le_mul (Nat.mul_le_mul_left 430000 hl) (by omega : 101 ≤ q)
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
  have big : 2*M*29+7 ≤ 430000*t := by change 2*462231*29+7 ≤ _; omega
  have low : 0 < p*q*r*s := by positivity
  intro z lo hi
  refine h5 z lo (hi.trans ?_)
  calc
    2*M*p*q*r*s*29+7 ≤ (2*M*29+7)*(p*q*r*s) := by nlinarith only [low]
    _ ≤ (430000*t)*(p*q*r*s) := Nat.mul_le_mul_right _ big
    _ = 430000*p*q*r*s*t := by ring

private theorem lift_blocks {k a b z : ℕ} (kp : 0 < k) (ku : k ≤ 191000) (ck : k.Coprime 63)
    (dv : M ∣ a) (ap : 0 < a) (bl : 1000000 ≤ b) (block : Covers a.properDivisors (b*29+7))
    (lo : 7 ≤ z) (hi : z ≤ b*k) : ∃ T ⊆ (a*k).properDivisors, ∑ x ∈ T, x = z := by
  have sub : a.properDivisors ⊆ (a*k).properDivisors := by
    intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dvd _, lt.trans_le (Nat.le_mul_of_pos_right _ kp)⟩
  by_cases hsmall : z ≤ b*29
  · exact (block.mono sub) z lo (by omega)
  have kl : 29 < k := by
    by_contra! h
    exact hsmall (hi.trans (Nat.mul_le_mul_left _ h))
  let w := 7+(z-7)%k
  let y := (z-7)/k
  have eq : w + y*k = z := by
    unfold w y
    rw [mul_comm _ k, add_assoc, Nat.mod_add_div, Nat.add_sub_of_le lo]
  have wu : w ≤ k+6 := by unfold w; have := Nat.mod_lt (z-7) kp; omega
  obtain ⟨T,hT,avoid,eT⟩ := residue ck ku kl (by unfold w; omega) wu
  have yl : 7 ≤ y := by
    by_contra! h
    have := Nat.mul_le_mul_right k (show y ≤ 6 by omega)
    omega
  have yh : y ≤ b := Nat.le_of_mul_le_mul_right (by omega : y*k ≤ b*k) kp
  obtain ⟨U,hU,eU⟩ := block y yl (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact avoid _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset ?_ ?_, ?_⟩
  · intro d hd
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dvd.trans dv,lt.trans_le (Nat.le_of_dvd ap dv)⟩)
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

private def factor (p d e f a : ℕ) := 11^d*23^e*29^f*p^a

private def core (p d e f a : ℕ) := 63*11^(d+1)*23^(e+1)*29^(f+1)*p^(a+1)

private def sigma (p d e f a : ℕ) := 104*geom 11 (d+1)*geom 23 (e+1)*geom 29 (f+1)*geom p (a+1)

private theorem exceptional {x y z : ℕ} (pos : 0 < z)
    (size : 1837690400007*x < 10^21)
    (eq : 3641302878720*y = 2*(1837690400007*x)+z) : 7 ≤ z := by
  by_contra! h
  have z6 : z = 6 := by
    have dv : 6 ∣ z := by
      rw [← Nat.dvd_add_right (show 6 ∣ 2*(1837690400007*x) by
        rw [← mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _), ← eq]
      exact dvd_mul_of_dvd_left (by decide) _
    exact le_antisymm (Nat.le_of_lt_succ h) (Nat.le_of_dvd pos dv)
  have eq' : 606883813120*y = 612563466669*x+1 := by
    rw [z6, ← mul_assoc] at eq
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
    rw [mul_add,← mul_assoc,← mul_assoc]
    exact eq
  have bez : 606883813120*(309026491429*y) = 606883813120*(311918582750*x)+(x+309026491429) := by
    rw [mul_left_comm,eq']
    ring
  have dv : 606883813120 ∣ x+309026491429 := by
    rw [← Nat.dvd_add_right (dvd_mul_right 606883813120 (311918582750*x)), ← bez]
    exact dvd_mul_right ..
  have xu : x < 1000000000 := Nat.lt_of_mul_lt_mul_left (size.trans (by decide))
  have lo := Nat.le_of_dvd (Nat.add_pos_right x (by decide : 0 < 309026491429)) dv
  exact (not_lt_of_ge lo) ((Nat.add_lt_add_right xu _).trans (by decide))

private theorem lower {p d e f a x y z : ℕ} (hp : p = 101 ∨ p = 103) (ku : factor p d e f a ≤ 191000)
    (size : core p d e f a * x < 10^21) (pos : 0 < z)
    (eq : sigma p d e f a * y = 2*(core p d e f a * x)+z) : 7 ≤ z := by
  have tab : ∀ d ∈ range 6, ∀ e ∈ range 4, ∀ f ∈ range 4, ∀ a ∈ range 3,
      factor p d e f a ≤ 191000 → 7 ≤ Nat.gcd (2*core p d e f a) (sigma p d e f a) ∨
        core p d e f a = 1837690400007 ∧ sigma p d e f a = 3641302878720 := by
    rcases hp with rfl|rfl <;> decide +kernel
  have kp : 0 < p := by omega
  have fac : 0 < factor p d e f a := by unfold factor; positivity
  have du : d < 6 := by
    by_contra! h
    have dv : 11^6 ∣ factor p d e f a := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow 11 h) _) _) _
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have eu : e < 4 := by
    by_contra! h
    have dv : 23^4 ∣ factor p d e f a := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow 23 h) _) _) _
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have fu : f < 4 := by
    by_contra! h
    have dv : 29^4 ∣ factor p d e f a := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 29 h) _) _
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by decide)
  have au : a < 3 := by
    by_contra! h
    have dv : p^3 ∣ factor p d e f a := dvd_mul_of_dvd_right (pow_dvd_pow p h) _
    exact absurd ((Nat.le_of_dvd fac dv).trans ku) (by rcases hp with rfl|rfl <;> decide)
  rcases tab d (mem_range.mpr du) e (mem_range.mpr eu) f (mem_range.mpr fu) a (mem_range.mpr au) ku
      with big|⟨hc,hs⟩
  · have dv := dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2*core p d e f a) (sigma p d e f a)) y
    rw [eq,← mul_assoc] at dv
    exact big.trans (Nat.le_of_dvd pos ((Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) x)).mp dv))
  rw [hc] at size eq
  rw [hs] at eq
  exact exceptional pos size eq

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {p : ℕ} (hp : p = 101 ∨ p = 103) (d e f a : ℕ) :
    ∑ x ∈ (core p d e f a).divisors, x = sigma p d e f a := by
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide +kernel
  unfold core sigma
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (63*11^(d+1)*23^(e+1)*29^(f+1)) (p^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    rcases hp with rfl|rfl <;> decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (63*11^(d+1)*23^(e+1)) (29^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (63*11^(d+1)) (23^(e+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul ((by decide : Nat.Coprime 63 11).pow_right _),
    geom_eq (by decide : Nat.Prime 11), geom_eq (by decide : Nat.Prime 23),
    geom_eq (by decide : Nat.Prime 29), geom_eq pp, show ∑ x ∈ Nat.divisors 63, x = 104 by decide]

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

private theorem not_weird {d e f a p q r s t j l b c : ℕ}
    (hp : p = 101 ∨ p = 103) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (ql : 103 ≤ q) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    let n := core p d e f a * q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n sz hw hd
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide +kernel
  have pl := pp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have tp := ht.pos
  have hl : 101 ≤ p := by omega
  let k := factor p d e f a * q^j*r^l*s^b*t^c
  have kp : 0 < k := by unfold k factor; positivity
  have nk : n = M*p*q*r*s*t*k := by
    unfold n core M k factor
    rw [pow_succ 11, pow_succ 23, pow_succ 29, pow_succ p, pow_succ q,
      pow_succ r, pow_succ s, pow_succ t]
    ring
  have bound := sz
  rw [nk] at bound
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (le_refl M) hl) ql) (by omega : 103 ≤ r)) (by omega : 103 ≤ s)
  have ku : k ≤ 191000 := by
    have := (Nat.mul_le_mul_right k (Nat.mul_le_mul low (by omega : 103 ≤ t))).trans_lt bound
    change 462231*101*103*103*103*103*k < 10^21 at this
    omega
  have tu : t ≤ 20000000 := by
    have := (Nat.mul_le_mul_right t low).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    change 462231*101*103*103*103*t < 10^21 at this
    omega
  have qu : q ≤ 10000 := by
    by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl M) hl) (by omega : 10000 ≤ q)) (by omega : 10000 ≤ r))
      (by omega : 10000 ≤ s)) (by omega : 10000 ≤ t)).trans_lt ((Nat.le_mul_of_pos_right _ kp).trans_lt bound)
    exact absurd this (by decide)
  have ck : k.Coprime 63 := by
    unfold k factor
    simp only [Nat.coprime_mul_iff_left]
    have aux : ∀ x : ℕ, x.Prime → 101 ≤ x → x.Coprime 63 := fun _ hx h =>
      (small_coprime hx h (by decide) (by decide)).symm
    exact ⟨⟨⟨⟨⟨⟨⟨(by decide : Nat.Coprime 11 63).pow_left _,
      (by decide : Nat.Coprime 23 63).pow_left _⟩,(by decide : Nat.Coprime 29 63).pow_left _⟩,
      (aux p pp hl).pow_left _⟩, (aux q hq (by omega)).pow_left _⟩, (aux r hr (by omega)).pow_left _⟩,
      (aux s hs (by omega)).pow_left _⟩, (aux t ht (by omega)).pow_left _⟩
  have fc : ∀ v : ℕ, v.Prime → p < v → (core p d e f a).Coprime v := by
    intro v hv pv
    have C := (coprime_base hv (by omega)).mul_left ((Nat.coprime_primes pp hv).mpr pv.ne)
    unfold core
    unfold M at C
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (Nat.succ_pos _)] at C ⊢
    exact C
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have lo : 7 ≤ z+1 := by
    let x := q^(j+1)*r^(l+1)*s^(b+1)*t^(c+1)
    have split : n = core p d e f a*x := by unfold n x; simp only [mul_assoc]
    have cp : (core p d e f a).Coprime x := by
      unfold x
      simp only [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      exact ⟨⟨⟨fc q hq pq, fc r hr (by omega)⟩, fc s hs (by omega)⟩,fc t ht (by omega)⟩
    have dv : factor p d e f a ∣ k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    rw [split, cp.sum_divisors_mul,core_sum hp] at excess
    exact lower hp ((Nat.le_of_dvd kp dv).trans ku) (split ▸ sz) (by omega) excess
  have hi : z+1 ≤ 2*M*p*q*r*s*k := by
    let v := core p d e f a*q^(j+1)*r^(l+1)*s^(b+1)
    have hv : 0 < v := by unfold v core; positivity
    have cv : v.Coprime t := by
      unfold v
      rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
      exact ⟨⟨⟨fc t ht (by omega), ((Nat.coprime_primes hq ht).mpr (by omega)).pow_left _⟩,
        ((Nat.coprime_primes hr ht).mpr (by omega)).pow_left _⟩, ((Nat.coprime_primes hs ht).mpr st.ne).pow_left _⟩
    have h := Nat.mul_le_mul_right t (upper (j := c) hv ht cv hd excess)
    have hn : v*t^(c+1) = M*p*q*r*s*t*k := nk
    apply Nat.le_of_mul_le_mul_right _ tp
    refine h.trans (le_of_eq ?_)
    rw [mul_assoc (2*v),← pow_succ,mul_assoc 2 v,hn]
    ring
  have dm : M ∣ M*p*q*r*s*t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _
  have bl : 1000000 ≤ 2*M*p*q*r*s := by
    have := Nat.mul_le_mul_left 2 low
    simp only [← mul_assoc] at this
    exact le_trans (by decide) this
  have block := blocks pp hq hr hs ht hl pq qr rs st tu (by omega) qu
  have repr : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = z+1 := by
    rw [nk]
    exact lift_blocks kp ku ck dm (by unfold M; positivity) bl block lo hi
  obtain ⟨T,hT,he⟩ := repr
  apply hw.2
  have np : 0 < n := by unfold n core; positivity
  refine ⟨np, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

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

private theorem closes {p cut : ℕ} (hp : p = 101 ∨ p = 103) (pc : p < cut) (cl : 103 ≤ cut)
    (xs ys : List (ℕ × ℕ))
    (hx : List.Forall₂ Fits [(3,2,true),(7,1,true),(11,1,false),(23,1,false),(29,1,false),(p,1,false)] xs)
    (hy : ys.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧
        0 < x.2 ∧ rest (x.1 + 2)) (fun _ : ℕ => True) cut) (hlen : ys.length = 4) :
    let n := ((xs ++ ys).map fun (q,j) => q^j).prod
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨r,l⟩,⟨s,b⟩,⟨t,c⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨ql, _, hq, _, hj, hqr, _, hr, _, hl, hrs, _, hs, _, hb, hst, _, ht, _, hc, _⟩ := hy
  obtain ⟨_, rfl, h₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, h₂⟩ := fixed_slot h₁
  obtain ⟨d, _, rfl, h₃⟩ := free_slot h₂
  obtain ⟨e, _, rfl, h₄⟩ := free_slot h₃
  obtain ⟨f, _, rfl, h₅⟩ := free_slot h₄
  obtain ⟨a, _, rfl, h₆⟩ := free_slot h₅
  obtain rfl := List.forall₂_nil_left_iff.mp h₆
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc]
  exact not_weird (d := d) (e := e) (f := f) (a := a) (j := j) (l := l) (b := b) (c := c)
    hp hq hr hs ht (by omega) (by omega) (by omega) (by omega) (by omega)

end OMA.Pair101

open OMA.Pair101

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  constructor
  · intro xs ys hfit _
    exact closes (p := 101) (cut := 103) (Or.inl rfl) (by decide) (by decide) xs ys hfit.1 hfit.2.1 hfit.2.2
  · intro xs ys hfit _
    exact closes (p := 103) (cut := 105) (Or.inr rfl) (by decide) (by decide) xs ys hfit.1 hfit.2.1 hfit.2.2
