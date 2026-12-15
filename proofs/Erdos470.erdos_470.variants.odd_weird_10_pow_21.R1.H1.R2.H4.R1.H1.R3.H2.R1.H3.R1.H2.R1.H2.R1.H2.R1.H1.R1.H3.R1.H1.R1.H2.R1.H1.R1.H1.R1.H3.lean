import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1
-- Credit: @para1lel
-- H3 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 2, true), (5, 1, true), (29, 1, false)] 31 7 (10 ^ 21) ∧     closes [(3, 2, true), (5, 1, true), (37, 1, false), (41, 1, false)] 43 6 (10 ^ 21) ∧     closes [(3, 2, true), (5, 2, false), (29, 1, false)] 31 7 (10 ^ 21) ∧     closes [(3, 2, true), (5, 2, false)] 33 8 (10 ^ 21) ∧     closes [(3, 2, true), (5, 2, false), (31, 1, false), (37, 1, false)] 39 6 (10 ^ 21) ∧     closes [(3, 2, true), (5, 2, false), (31, 1, false), (41, 1, false)] 43 6 (10 ^ 21) ∧     closes [(3, 2, true), (5, 2, false), (31, 1, false)] 45 7 (10 ^ 21) ∧     closes [(3, 2, true), (5, 2, false), (31, 1, false), (43, 1, false)] 61 6 (10 ^ 21) ∧     closes [(3, 2, true), (5, 2, false), (31, 1, false), (43, 1, false), (47, 1, false)] 69 5 (10 ^ 21) ∧     closes [(3, 2, true), (5, 1, false), (29, 1, false)] 31 7 (10 ^ 21) ∧     closes [(3, 2, true), (5, 1, false), (31, 1, false)] 33 7 (10 ^ 21)) →   closes [(3, 2, true), (5, 1, false)] 25 8 (10 ^ 21)

/- The only prefixes left by the supplied reductions have exactly one 5.
The abundance bound restricts the next two primes to 37 or 41, then 43
or 47. On each resulting product the divisor sums fill an interval, with
all smaller values congruent to 6 modulo 12 also represented. -/
namespace OMA.NineFiveEight
open Finset

private def holes (z : ℕ) : Prop := z < 164 ∧ z % 12 ≠ 6
private instance (z : ℕ) : Decidable (holes z) := by unfold holes; infer_instance
private def Reach (n z : ℕ) : Prop := ∃ T ⊆ n.divisors, ∑ i ∈ T, i = z
private def Good (n : ℕ) : Prop := ∀ z, 10*z ≤ 7*n → ¬ holes z → Reach n z

/-- Every sum from c through n−c has a witness. -/
def Covers (c : ℕ) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, c ≤ z → z + c ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {c : ℕ} {A B : Finset ℕ} {n : ℕ} (h : Covers c A n) (ab : A ⊆ B) : Covers c B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {c : ℕ} {A : Finset ℕ} {n d : ℕ} (h : Covers c A n) (hd : d ∉ A)
    (gap : d + 2*c ≤ n) : Covers c (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + c ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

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

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 328 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n c : ℕ} (base : Covers c A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) (cl : c ≤ 164) :
    Covers c (A ∪ L.toFinset) (n+L.sum) := by
  induction L generalizing A n with
  | nil => simpa using base
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have step := base.adjoin (dis d (by simp)) (by have := ok.1; omega)
    have hdis : ∀ v ∈ L, v ∉ insert d A := by
      intro v hv h
      rcases mem_insert.mp h with rfl|h
      · exact hd hv
      exact dis v (List.mem_cons_of_mem _ hv) h
    simpa [add_assoc] using ih step hn hdis ok.2

private def certify (n : ℕ) (L R : List ℕ) : Prop :=
  L.Nodup ∧ (∀ x ∈ L, x ∣ n) ∧ R.Nodup ∧ (∀ x ∈ R, x ∣ n ∧ x ∉ L.toFinset) ∧
  ((mask L >>> 164) % 2^(L.sum-327) = 2^(L.sum-327)-1) ∧
  (∀ z ∈ List.range 164, ¬ holes z → (mask L).testBit z = true) ∧
  growth L.sum R = true ∧ 7*n+1640 ≤ 10*(L.sum+R.sum)

private instance certDec (n : ℕ) (L R : List ℕ) : Decidable (certify n L R) := by unfold certify; infer_instance

private theorem good_of_cert {n : ℕ} {L R : List ℕ} (pos : 0 < n) (h : certify n L R) : Good n := by
  obtain ⟨hn,ds,nod,dis,bits,small,ok,lim⟩ := h
  have ha : Covers 164 L.toFinset L.sum := by
    intro z lo hi
    apply witness hn
    have hh := congrArg (fun t : ℕ => t.testBit (z-164)) bits
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      Nat.add_sub_of_le lo] at hh
    have hz : z-164 < L.sum-327 := by omega
    simpa only [decide_eq_true hz, Bool.true_and] using hh
  have cov := extend_list ha nod (fun v hv => (dis v hv).2) ok le_rfl
  have inc : L.toFinset ⊆ n.divisors := fun v hv => Nat.mem_divisors.mpr ⟨ds v (List.mem_toFinset.mp hv),pos.ne'⟩
  intro z up nz
  by_cases lo : 164 ≤ z
  · refine (cov.mono (B := n.divisors) ?_) z lo (by omega)
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact inc h
    exact Nat.mem_divisors.mpr ⟨(dis d (List.mem_toFinset.mp h)).1,pos.ne'⟩
  obtain ⟨T,ht,e⟩ := witness hn (small z (List.mem_range.mpr (by omega)) nz)
  exact ⟨T,ht.trans inc,e⟩

private def seed (d m : ℕ) := [1,3,5,9,15,d,m,45,3*d,3*m,5*d,5*m]
private def rest (d m : ℕ) := [9*d,9*m,15*d,15*m,d*m,45*d,45*m,3*d*m,5*d*m,9*d*m,15*d*m]

private theorem seed_test : ∀ d ∈ [37,41], ∀ m ∈ [43,47],
    certify (45*d*m) (seed d m) (rest d m) := by decide +kernel

private theorem reach_union {a b k r u : ℕ} (hb : 0 < b) (hk : 0 < k)
    (ab : a ∣ b) (left : ∃ T ⊆ a.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = r)
    (right : Reach b u) : Reach (b*k) (r+u*k) := by
  obtain ⟨T,hT,dis,eq⟩ := left
  obtain ⟨U,hU,eu⟩ := right
  have hp := Nat.mul_pos hb hk
  have dj : Disjoint T (U.image (· * k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact dis _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset ?_ ?_, ?_⟩
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left ((Nat.mem_divisors.mp (hT hd)).1.trans ab) _,hp.ne'⟩
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.mem_divisors.mp (hU hx)).1 _,hp.ne'⟩
  rw [sum_union dj,sum_image,eq]
  · rw [← sum_mul,eu]
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hk e

private theorem no_gap {w : ℕ} (h : 164 ≤ w) : ¬ holes w := fun hw => (Nat.not_lt_of_ge h) hw.1

private theorem Good.grow {a k : ℕ} (h : Good a) (kp : 0 < k)
    (large : 10*(164+164*k) ≤ 7*a) : Good (a*k) := by
  intro z hi nz
  by_cases small : 10*z ≤ 7*a
  · obtain ⟨U,hU,e⟩ := h _ small nz
    exact ⟨U,fun x hx => Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hU hx)).1 k,
      (Nat.mul_pos (by omega) kp).ne'⟩,e⟩
  let w := 164+(z-164)%k
  let y := (z-164)/k
  have eq : w+y*k = z := by
    unfold w y
    rw [mul_comm _ k,add_assoc,Nat.mod_add_div,Nat.add_sub_of_le (by omega)]
  have wu : w < 164+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  have wl : 164 ≤ w := Nat.le_add_right ..
  obtain ⟨V,hV,eV⟩ := h w (by omega) (no_gap wl)
  have yl : 164 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  let T := V.filter fun v => ¬ k ∣ v
  obtain ⟨u,hu⟩ : k ∣ ∑ x ∈ V with k ∣ x, x := dvd_sum fun x hx => (mem_filter.mp hx).2
  have sw : (∑ x ∈ T, x)+(y+u)*k = z := by
    have hs := sum_filter_add_sum_filter_not V (fun v => k ∣ v) id
    change (∑ x ∈ V with k ∣ x, x)+(∑ x ∈ T, x) = ∑ x ∈ V, x at hs
    rw [hu,eV] at hs
    rw [add_mul,mul_comm u k]; omega
  have yh : 10*(y+u) ≤ 7*a := by
    apply Nat.le_of_mul_le_mul_right _ kp
    rw [mul_assoc 10,mul_assoc 7]; omega
  rw [← sw]
  exact reach_union (by omega) kp dvd_rfl
    ⟨T,(filter_subset _ _).trans hV,fun _ hx => (mem_filter.mp hx).2,rfl⟩ (h _ yh (no_gap (by omega)))

set_option maxHeartbeats 450000 in
private theorem large_good {d m p q r s t u k : ℕ} (dc : d ∈ [37,41]) (mc : m ∈ [43,47])
    (dl : 37 ≤ d) (ml : 43 ≤ m) (mp : m < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (st : s < t) (tuord : t < u) (pu : p < 100) (kp : 0 < k)
    (sz : 45*d*m*p*q*r*s*t*u*k < 10^21) : Good (45*d*m*p*q*r*s*t*u*k) := by
  have bnd := (Nat.le_mul_of_pos_right _ kp).trans_lt sz
  have l2 := Nat.mul_le_mul (Nat.mul_le_mul_left 45 dl) ml
  have g2 := good_of_cert (by omega) (seed_test d dc m mc)
  have g3 := g2.grow (by omega : 0 < p) (by omega)
  have l3 := Nat.mul_le_mul l2 (by omega : 37 ≤ p)
  have qu : q < 1000 := by
    by_contra! big
    have lim := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul l3 big) (by omega : 1000 ≤ r)) (by omega : 1000 ≤ s)) (by omega : 1000 ≤ t)) (by omega : 1000 ≤ u)).trans_lt bnd
    exact absurd lim (by decide)
  have g4 := g3.grow (by omega : 0 < q) (by omega)
  have l4 := Nat.mul_le_mul l3 (by omega : 37 ≤ q)
  have ru : r < 3000 := by
    by_contra! big
    have lim := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul l4 big) (by omega : 3000 ≤ s)) (by omega : 3000 ≤ t)) (by omega : 3000 ≤ u)).trans_lt bnd
    exact absurd lim (by decide)
  have g5 := g4.grow (by omega : 0 < r) (by omega)
  have l5 := Nat.mul_le_mul l4 (by omega : 37 ≤ r)
  have su : s < 10000 := by
    by_contra! big
    have lim := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul l5 big) (by omega : 10000 ≤ t)) (by omega : 10000 ≤ u)).trans_lt bnd
    exact absurd lim (by decide)
  have g6 := g5.grow (by omega : 0 < s) (by omega)
  have l6 := Nat.mul_le_mul l5 (by omega : 37 ≤ s)
  have tu : t < 100000 := by
    by_contra! big
    have lim := (Nat.mul_le_mul (Nat.mul_le_mul l6 big) (by omega : 100000 ≤ u)).trans_lt bnd
    exact absurd lim (by decide)
  have g7 := g6.grow (by omega : 0 < t) (by omega)
  have l7 := Nat.mul_le_mul l6 (by omega : 37 ≤ t)
  have uu : u < 300000000 := by
    by_contra! big
    have lim := (Nat.mul_le_mul l7 big).trans_lt bnd
    exact absurd lim (by decide)
  have g8 := g7.grow (by omega : 0 < u) (by omega)
  have l8 := Nat.mul_le_mul l7 (by omega : 37 ≤ u)
  have ku : k < 10000000 := by
    have := (Nat.mul_le_mul_right k l8).trans_lt sz
    omega
  exact g8.grow kp (by omega)

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)
private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : a < p) (ha : 0 < a) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm
private theorem even_geom_one {p : ℕ} (hp : p.Prime) (pl : 29 ≤ p) : 2 ∣ geom p 1 := by
  obtain ⟨u,h⟩ := hp.odd_of_ne_two (by omega)
  change 2 ∣ 1 + p^1
  rw [pow_one]
  omega

/-- A growing product with its divisor sum, largest prime, and the number of
large primes already processed. The last condition tracks an extra copy of
every large prime when the divisor sum is not divisible by four. -/
private def Prefix (i p n s : ℕ) : Prop :=
  (∑ x ∈ n.divisors, x = s) ∧ (∀ q, Nat.Prime q → p < q → n.Coprime q) ∧
  Odd n ∧ 3 ∣ n ∧ 6 ∣ s ∧ (4 ∣ s ∨ 45*1369^i ≤ n)

private theorem first_prefix : Prefix 0 5 45 78 := by
  refine ⟨?_,?_,⟨22,by decide⟩,by decide,by decide,Or.inr (by decide)⟩
  · have cp : Nat.Coprime (3^2) (5^1) := by decide
    change (∑ x ∈ (3^2*5^1 : ℕ).divisors, x) = 78
    rw [cp.sum_divisors_mul,geom_eq (by decide : Nat.Prime 3),geom_eq (by decide : Nat.Prime 5)]
    decide
  intro q hq lt
  exact ((small_coprime hq (by omega : 3 < q) (by decide)).pow_left 2).mul_left
    (small_coprime hq lt (by decide))

private theorem Prefix.more {i p n s q : ℕ} (x : Prefix i p n s) (hp : p < q)
    (hq : q.Prime) (lo : 37 ≤ q) (e : ℕ) : Prefix (i+1) q (n*q^(e+1)) (s*geom q (e+1)) := by
  obtain ⟨eq,cp,odd,div3,div6,high⟩ := x
  refine ⟨?_,?_,odd.mul ((hq.odd_of_ne_two (by omega)).pow),dvd_mul_of_dvd_left div3 _,
    dvd_mul_of_dvd_left div6 _,?_⟩
  · rw [((cp q hq hp).pow_right _).sum_divisors_mul,eq,geom_eq hq]
  · exact fun r hr l => (cp r hr (hp.trans l)).mul_left ((small_coprime hr l hq.pos).pow_left _)
  rcases high with h|h
  · exact Or.inl (dvd_mul_of_dvd_left h _)
  cases e with
  | zero => exact Or.inl (Nat.mul_dvd_mul (dvd_trans (by decide : 2 ∣ 6) div6) (even_geom_one hq (by omega)))
  | succ e =>
    right
    rw [pow_succ 1369,← mul_assoc]
    refine Nat.mul_le_mul h ?_
    exact (Nat.pow_le_pow_left lo 2).trans (Nat.pow_le_pow_right hq.pos (by omega))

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

private theorem crude {p d x y : ℕ} (h : Ratio p d x y) :
    (p-d)*y ≤ p*x := by
  rw [Nat.sub_mul]
  have := h.2
  omega

private theorem join_le {a b c d u v x y : ℕ} (h : a*x ≤ b*y) (k : c*u ≤ d*v) :
    a*c*(x*u) ≤ b*d*(y*v) := by
  rw [mul_mul_mul_comm a c, mul_mul_mul_comm b d]
  exact Nat.mul_le_mul h k
private def number (d m p q r s t u a b c e f g h j : ℕ) :=
  45*d^(a+1)*m^(b+1)*p^(c+1)*q^(e+1)*r^(f+1)*s^(g+1)*t^(h+1)*u^(j+1)

private def sigma (d m p q r s t u a b c e f g h j : ℕ) :=
  78*geom d (a+1)*geom m (b+1)*geom p (c+1)*geom q (e+1)*geom r (f+1)*geom s (g+1)*geom t (h+1)*geom u (j+1)

private theorem compare_ratio {d m p q r s t u a b c e f g h j : ℕ} (D M P Q R S T U : ℕ)
    (hd : D ≤ d) (hm : M ≤ m) (hp : P ≤ p) (hq : Q ≤ q) (hr : R ≤ r) (hs : S ≤ s) (ht : T ≤ t) (hu : U ≤ u) :
    45*(D-1)*(M-1)*(P-1)*(Q-1)*(R-1)*(S-1)*(T-1)*(U-1) * sigma d m p q r s t u a b c e f g h j ≤
      78*D*M*P*Q*R*S*T*U * number d m p q r s t u a b c e f g h j := by
  have start : 45 * 78 ≤ 78 * 45 := by decide
  exact (join_le (join_le (join_le (join_le (join_le (join_le (join_le (join_le start
    (crude (ratio_one hd (a+1))))
    (crude (ratio_one hm (b+1))))
    (crude (ratio_one hp (c+1))))
    (crude (ratio_one hq (e+1))))
    (crude (ratio_one hr (f+1))))
    (crude (ratio_one hs (g+1))))
    (crude (ratio_one ht (h+1))))
    (crude (ratio_one hu (j+1))))

private theorem next_prime {p A B : ℕ} (pr : p.Prime) (lo : A < p)
    (gap : ∀ v ∈ List.range B, A < v → ¬ Nat.Prime v) : B ≤ p := by
  by_contra! h
  exact gap p (List.mem_range.mpr h) lo pr

set_option maxHeartbeats 500000 in
private theorem restrict {d m p q r s t u a b c e f g h j : ℕ}
    (dl : 37 ≤ d) (ml : 43 ≤ m) (dm : d < m) (mp : m < p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (hd : d.Prime) (hm : m.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (ab : 2*number d m p q r s t u a b c e f g h j < sigma d m p q r s t u a b c e f g h j) :
    d ∈ [37,41] ∧ m ∈ [43,47] ∧ p < 100 ∧
      10*sigma d m p q r s t u a b c e f g h j ≤ 27*number d m p q r s t u a b c e f g h j := by
  have du : d < 43 := by
    by_contra! big
    have m47 := next_prime hm (by omega : 43 < m) (B := 47) (by decide)
    have p53 := next_prime hp (by omega : 47 < p) (B := 53) (by decide)
    have q59 := next_prime hq (by omega : 53 < q) (B := 59) (by decide)
    have r61 := next_prime hr (by omega : 59 < r) (B := 61) (by decide)
    have s67 := next_prime hs (by omega : 61 < s) (B := 67) (by decide +kernel)
    have t71 := next_prime ht (by omega : 67 < t) (B := 71) (by decide +kernel)
    have u73 := next_prime hu (by omega : 71 < u) (B := 73) (by decide +kernel)
    have low := compare_ratio (d := d) (m := m) (p := p) (q := q) (r := r) (s := s) (t := t) (u := u)
      (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
      43 47 53 59 61 67 71 73 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have mu : m < 53 := by
    by_contra! big
    have p59 := next_prime hp (by omega : 53 < p) (B := 59) (by decide)
    have q61 := next_prime hq (by omega : 59 < q) (B := 61) (by decide)
    have r67 := next_prime hr (by omega : 61 < r) (B := 67) (by decide +kernel)
    have s71 := next_prime hs (by omega : 67 < s) (B := 71) (by decide +kernel)
    have t73 := next_prime ht (by omega : 71 < t) (B := 73) (by decide +kernel)
    have u79 := next_prime hu (by omega : 73 < u) (B := 79) (by decide +kernel)
    have low := compare_ratio (d := d) (m := m) (p := p) (q := q) (r := r) (s := s) (t := t) (u := u)
      (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
      37 53 59 61 67 71 73 79 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have pu : p < 100 := by
    by_contra! big
    have low := compare_ratio (d := d) (m := m) (p := p) (q := q) (r := r) (s := s) (t := t) (u := u)
      (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
      37 43 100 100 100 100 100 100 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have dc := (by decide : ∀ v ∈ List.range 43, 37 ≤ v → Nat.Prime v → v ∈ [37,41]) d
    (List.mem_range.mpr du) dl hd
  have mc := (by decide : ∀ v ∈ List.range 53, 43 ≤ v → Nat.Prime v → v ∈ [43,47]) m
    (List.mem_range.mpr mu) ml hm
  refine ⟨dc,mc,pu,?_⟩
  have low := compare_ratio (d := d) (m := m) (p := p) (q := q) (r := r) (s := s) (t := t) (u := u)
      (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
      37 37 37 37 37 37 37 37 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

private theorem finish {n s u : ℕ} (F : Prefix 8 u n s) (sz : n < 10^21)
    (ok : Good n) (up : 10*s ≤ 27*n) (hw : n.Weird) : False := by
  obtain ⟨eq,_,odd,div3,div6,high⟩ := F
  obtain ⟨w,ow⟩ := odd
  have div4 : 4 ∣ s := high.resolve_right (by omega)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
  have nz : ¬ holes (z+1) := by unfold holes; omega
  obtain ⟨T,hT,et⟩ := ok (z+1) (by omega) nz
  have sub : T ⊆ n.properDivisors := by
    intro x hx
    have le : x ≤ z+1 := by rw [← et]; exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hx
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hT hx)).1,by omega⟩
  apply hw.2
  refine ⟨by omega, n.properDivisors \ T, sdiff_subset, ?_⟩
  have h := sum_sdiff (f := fun i => i) sub
  change ∑ i ∈ n.properDivisors \ T, i = n
  omega

set_option maxHeartbeats 650000 in
private theorem excluded {d m p q r s t u a b c e f g h j : ℕ}
    (dl : 37 ≤ d) (ml : 43 ≤ m) (dm : d < m) (mp : m < p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (hd : d.Prime) (hm : m.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (sz : number d m p q r s t u a b c e f g h j < 10^21) (hw : (number d m p q r s t u a b c e f g h j).Weird) : False := by
  have F1 := first_prefix.more (by omega : 5 < d) hd (by omega) a
  have F2 := F1.more dm hm (by omega) b
  have F3 := F2.more mp hp (by omega) c
  have F4 := F3.more pq hq (by omega) e
  have F5 := F4.more qr hr (by omega) f
  have F6 := F5.more rs hs (by omega) g
  have F7 := F6.more st ht (by omega) h
  have F8 := F7.more tu hu (by omega) j
  let n := number d m p q r s t u a b c e f g h j
  let S := sigma d m p q r s t u a b c e f g h j
  have F : Prefix 8 u n S := F8
  have ab : 2*n < S := by
    have eq := F.1
    have ha : n < ∑ x ∈ n.properDivisors, x := hw.1
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
    omega
  obtain ⟨dc,mc,pu,up⟩ := restrict (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j) dl ml dm mp pq qr rs st tu hd hm hp hq hr hs ht hu ab
  refine finish F sz ?_ up hw
  let k := d^a*m^b*p^c*q^e*r^f*s^g*t^h*u^j
  have kp : 0 < k := by
    have dpos := hd.pos; have mpos := hm.pos; have ppos := hp.pos; have qpos := hq.pos; have rpos := hr.pos; have spos := hs.pos; have tpos := ht.pos; have upos := hu.pos
    unfold k
    positivity
  have nk : n = 45*d*m*p*q*r*s*t*u*k := by
    unfold n number k
    rw [pow_succ d, pow_succ m, pow_succ p, pow_succ q, pow_succ r, pow_succ s, pow_succ t, pow_succ u]
    ring
  change n < 10^21 at sz
  change Good n
  rw [nk] at sz ⊢
  exact large_good dc mc dl ml mp pq qr rs st tu pu kp sz

private abbrev Tail (xs : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  xs.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧
    0 < x.2 ∧ rest (x.1+2)) (fun _ : ℕ => True) k

private theorem remainder {d m a b : ℕ} {ys : List (ℕ × ℕ)}
    (dl : 37 ≤ d) (ml : 43 ≤ m) (dm : d < m) (hd : d.Prime) (hm : m.Prime)
    (len : ys.length = 6) (hy : Tail ys (m+2)) :
    let n := (([(3,2),(5,1),(d,a+1),(m,b+1)] ++ ys).map fun (p,e) => p^e).prod
    n < 10^21 → n.Weird → False := by
  obtain ⟨⟨p,ic⟩,ys₅,rfl,len₅⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨q,ie⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₅
  obtain ⟨⟨r,if'⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨s,ig⟩,⟨t,ih⟩,⟨u,ij⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [Tail,List.foldr_cons,List.foldr_nil] at hy
  obtain ⟨mp,_,hp,_,cp,pq,_,hq,_,ep,qr,_,hr,_,fp,rs,_,hs,_,gp,st,_,ht,_,hp',tu,_,hu,_,jp,_⟩ := hy
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero cp.ne'
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero fp.ne'
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero gp.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp'.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact excluded (a := a) (b := b) (c := c) (e := e) (f := f) (g := g) (h := h) (j := j)
    dl ml dm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hd hm hp hq hr hs ht hu

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem get_slots {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits [(3,2,true),(5,1,false)] xs) :
    ∃ b : ℕ, xs = [(3,2),(5,b)] ∧ 1 ≤ b := by
  cases h with
  | cons h₃ rest =>
    cases rest with
    | cons h₅ rest =>
      cases rest
      refine ⟨_,?_,h₅.2.2.1⟩
      apply congrArg₂ List.cons
      · exact Prod.ext h₃.2.1.symm (h₃.2.2.2 rfl).symm
      apply congrArg₂ List.cons
      · exact Prod.ext h₅.2.1.symm rfl
      rfl

end OMA.NineFiveEight
open OMA.NineFiveEight

set_option maxHeartbeats 500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h xs ys hyp valid
  obtain ⟨_,pair,_,many,_,_,_,_,_,h29,h31⟩ := h
  obtain ⟨slots,tail,len⟩ := hyp
  obtain ⟨v,rfl,vp⟩ := get_slots slots
  obtain ⟨⟨d,ea⟩,ys₇,rfl,len₇⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨m,eb⟩,ys,rfl,len₆⟩ := List.length_eq_succ_iff.mp len₇
  obtain ⟨dl,dp,hd,od,ap,dm,mp,hm,om,bp,rest⟩ := tail
  change 25 ≤ d at dl
  change d+2 ≤ m at dm
  change d.Prime at hd
  change m.Prime at hm
  have s3 : Fits (3,2,true) (3,2) := ⟨by dsimp; decide,rfl,le_rfl,fun _ => rfl⟩
  have s5 : Fits (5,1,false) (5,v) := ⟨by dsimp; decide,rfl,vp,by simp⟩
  have sd : Fits (d,1,false) (d,ea) := ⟨hd,rfl,ap,by simp⟩
  by_cases d29 : d = 29
  · subst d
    exact h29 [(3,2),(5,v),(29,ea)] ((m,eb)::ys)
      ⟨.cons s3 (.cons s5 (.cons sd .nil)),⟨dm,mp,hm,om,bp,rest⟩,len₇⟩ valid
  by_cases d31 : d = 31
  · subst d
    exact h31 [(3,2),(5,v),(31,ea)] ((m,eb)::ys)
      ⟨.cons s3 (.cons s5 (.cons sd .nil)),⟨dm,mp,hm,om,bp,rest⟩,len₇⟩ valid
  have dmin : 37 ≤ d := by
    by_contra! lt
    exact (by decide : ∀ i ∈ List.range 37, 25 ≤ i → i ≠ 29 → i ≠ 31 → ¬ Nat.Prime i)
      d (List.mem_range.mpr lt) dl d29 d31 hd
  by_cases v2 : 2 ≤ v
  · have s52 : Fits (5,2,false) (5,v) := ⟨by dsimp; decide,rfl,v2,by simp⟩
    exact many [(3,2),(5,v)] ((d,ea)::(m,eb)::ys)
      ⟨.cons s3 (.cons s52 .nil),⟨by dsimp; omega,dp,hd,od,ap,dm,mp,hm,om,bp,rest⟩,by simp [len₆]⟩ valid
  have v1 : v = 1 := by omega
  subst v
  by_cases small : m < 43
  · have me := (by decide : ∀ i ∈ List.range 43, 39 ≤ i → Nat.Prime i → i = 41)
      m (List.mem_range.mpr small) (by omega) hm
    have de := (by decide : ∀ i ∈ List.range 40, 37 ≤ i → Nat.Prime i → i = 37)
      d (List.mem_range.mpr (by omega)) dmin hd
    subst d m
    have s51 : Fits (5,1,true) (5,1) := ⟨by dsimp; decide,rfl,le_rfl,fun _ => rfl⟩
    have sm : Fits (41,1,false) (41,eb) := ⟨hm,rfl,bp,by simp⟩
    exact pair [(3,2),(5,1),(37,ea),(41,eb)] ys
      ⟨.cons s3 (.cons s51 (.cons sd (.cons sm .nil))),rest,len₆⟩ valid
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ap.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  exact fun sz hw _ => remainder (a := a) (b := b) dmin (by omega) (by omega) hd hm len₆ rest sz hw

