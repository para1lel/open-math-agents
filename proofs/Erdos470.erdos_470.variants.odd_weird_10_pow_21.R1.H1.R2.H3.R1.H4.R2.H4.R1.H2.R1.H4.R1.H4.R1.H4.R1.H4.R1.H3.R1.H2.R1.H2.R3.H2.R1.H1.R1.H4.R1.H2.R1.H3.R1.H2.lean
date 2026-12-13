import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1

/- The prefix 3³·7·13²·23·29 becomes abundant when 7 is repeated.
AM-GM bounds the remaining multiplicity. The 23- and 29-powers then
force the excess past the gaps in the divisor subset sums. We cover
the excess by four coprime dilations, keeping an additional divisor
when both 23 and 29 are squared. -/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private def Reaches (D : Finset ℕ) (t : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = t

private lemma Reaches.mono {D E : Finset ℕ} {t : ℕ} (h : Reaches D t) (sub : D ⊆ E) :
    Reaches E t := by
  obtain ⟨S,hS,e⟩ := h
  exact ⟨S,hS.trans sub,e⟩

private lemma Reaches.add {D : Finset ℕ} {t : ℕ} (h : Reaches D t) {d : ℕ} (fresh : d ∉ D) :
    Reaches (insert d D) (d+t) := by
  obtain ⟨S,hS,e⟩ := h
  exact ⟨insert d S,insert_subset_insert d hS,by rw [sum_insert (fun hd => fresh (hS hd)),e]⟩

-- Bit t records whether a subset has sum t.
private def mask : List ℕ → ℕ
  | [] => 1
  | d::ds => let n := mask ds; n ||| (n <<< d)

private lemma mask_sound (ds : List ℕ) (nd : ds.Nodup) (t : ℕ)
    (bit : (mask ds).testBit t = true) : Reaches ds.toFinset t := by
  induction ds generalizing t with
  | nil =>
    change ((2:ℕ)^0).testBit t = true at bit
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at bit
    exact ⟨∅,empty_subset _,by simpa using bit⟩
  | cons d ds ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons]
    simp only [mask,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at bit
    rcases bit with h | ⟨le,h⟩
    · exact (ih nd t h).mono (subset_insert _ _)
    · simpa only [Nat.add_sub_of_le le] using (ih nd (t-d) h).add
        (d := d) (by simpa using fresh)

private def seed : List ℕ :=
  [1,3,7,9,13,21,23,27,29,39,
   63,69,87,91,117,161,169,189,203,207,
   261,273]

-- Once the interval is long enough we need only the endpoints.
private def chain (lo : ℕ) : ℕ → List ℕ → ℕ
  | hi, [] => hi
  | hi, d::ds => if d+lo ≤ hi+1 then chain lo (hi+d) ds else 0

private def Covers (D : Finset ℕ) (lo hi : ℕ) :=
  ∀ t : ℕ, lo ≤ t → t ≤ hi → Reaches D t

private lemma grow (lo hi : ℕ) (xs ds : List ℕ) (nd : (ds ++ xs).Nodup)
    (h : Covers xs.toFinset lo hi) (pos : 0 < lo) :
    Covers (ds ++ xs).toFinset lo (chain lo hi ds) := by
  induction ds generalizing xs hi with
  | nil => simpa [chain] using h
  | cons d ds ih =>
    change (d :: (ds ++ xs)).Nodup at nd
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    simp only [List.mem_append,not_or] at fresh
    rw [chain]
    split
    · rename_i hb
      have nd' : (ds ++ d :: xs).Nodup := by
        obtain ⟨nd₁,nd₂,disj⟩ := List.nodup_append.mp nd
        refine List.nodup_append.mpr ⟨nd₁,List.nodup_cons.mpr ⟨fresh.2,nd₂⟩,?_⟩
        intro a ha b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact fun e => fresh.1 (e ▸ ha)
        · exact disj a ha b hb
      have sub : (ds ++ d :: xs).toFinset ⊆ (d :: ds ++ xs).toFinset := by
        intro a hmem
        simp at hmem ⊢
        tauto
      have step : Covers (d :: xs).toFinset lo (hi+d) := by
        rw [List.toFinset_cons]
        intro t hl hu
        by_cases ht : t ≤ hi
        · exact (h t hl ht).mono (subset_insert _ _)
        · have eq : d + (t-d) = t := by omega
          simpa only [eq] using (h (t-d) (by omega) (by omega)).add
            (d := d) (by simpa using fresh.2)
      exact fun t l u => (ih _ _ nd' step _ l u).mono sub
    · intro t ht hu
      omega

private def B : ℕ := 27*7*169*23*29

private def more : List ℕ :=
  [299,351,377,483,507,609,621,667,783,
   819,897,1131,1183,1449,1521,1827,2001,2093,
   2457,2639,2691,3393,3549,3887,4347,4563,4669,
   4901,5481,6003,6279,7917,8073,8671,10179,10647,
   11661,14007,14703,18009,18837,23751,26013,27209,31941,
   34307,34983,42021,44109,56511,60697,71253,78039,81627,
   102921,104949,112723,126063,132327,182091,234117,244881,308763,
   338169,546273,734643,789061,926289,1014507,1638819,2367183,3043521,
   7101549]

set_option maxRecDepth 5000 in
private lemma base_interval : Covers B.divisors 19 20000000 := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 20000000 ≤ chain 19 1000 more := by decide +kernel
  have cert : ∀ u ∈ List.range 1001, 19 ≤ u → (mask seed).testBit u = true := by decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have h : Covers seed.toFinset 19 1000 := fun u l r =>
    mask_sound _ (List.nodup_append.mp hd).2.1 u (cert u (List.mem_range.mpr (by omega)) l)
  exact fun t low ht => (grow 19 1000 seed more hd h (by decide) t low (ht.trans long)).mono sub

private lemma extra_interval : Covers (B*23).divisors 19 36000000 := by
  intro t l h
  have sub : B.divisors ⊆ (B*23).divisors := Nat.divisors_subset_of_dvd
    (by decide) (dvd_mul_right _ _)
  by_cases small : t ≤ 20000000
  · exact (base_interval t l small).mono sub
  obtain ⟨U,hu,e⟩ := base_interval (t-16896789) (by omega) (by omega)
  have fresh : 16896789 ∉ U := fun d => (show ¬16896789 ∣ B by decide)
    (Nat.mem_divisors.mp (hu d)).1
  refine ⟨insert 16896789 U,insert_subset (Nat.mem_divisors.mpr ⟨by decide,by decide⟩)
    (hu.trans sub),?_⟩
  rw [sum_insert fresh,e]; omega

private lemma dilate {b p H : ℕ} (bp : 0 < b) (pp : p.Prime) (np : ¬ p ∣ b)
    (room : 19*p + 19 ≤ H) (cov : Covers b.divisors 19 H) :
    Covers (b*p).divisors 19 (H*p) := by
  intro t low high
  have pos := pp.pos
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-19)/p
  have jlo : 19 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 19).trans high)
  let i := 19 + (t-19)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-19) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-19) p
    unfold i j
    omega
  obtain ⟨U,hU,eU⟩ := cov i (by unfold i; omega) ihi
  obtain ⟨V,hV,eV⟩ := cov j jlo jhi
  have disj : Disjoint U (V.image (p * ·)) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    obtain ⟨r,_,rfl⟩ := mem_image.mp h₂
    exact np (dvd_trans (dvd_mul_right p r) (Nat.mem_divisors.mp (hU h₁)).1)
  refine ⟨U ∪ V.image (p * ·),union_subset (hU.trans sb) ?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    rw [mul_comm p r]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp (hV hr)).1
      (dvd_refl p),(Nat.mul_pos bp pos).ne'⟩
  · rw [sum_union disj,sum_image (by exact fun _ _ _ _ e => Nat.mul_left_cancel pos e),
      eU,← mul_sum,eV,eq]

-- Separate multiples of p from the divisors prime to p. The latter divide
-- n / p^e, which sharpens the excess estimate whenever an exponent repeats.
private lemma excess_bound {n p e : ℕ} (hn : 0 < n) (hp : p.Prime)
    (pe : 0 < e) (dvd : p^e ∣ n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) :
    σ 1 n < 2*n + 2*(n / p^e) := by
  have def_lt {d : ℕ} (hd : d ∣ n) (big : 1 < d) : σ 1 (n/d) < 2*(n/d) := by
    have bad := prim (n/d) (Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd hd, Nat.div_lt_self hn big⟩)
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at bad
    omega
  have pd : p ∣ n := dvd_trans (dvd_pow_self p pe.ne') dvd
  have hl := Nat.mul_lt_mul_of_pos_left (def_lt pd hp.one_lt) hp.pos
  rw [show p*(2*(n/p)) = 2*n by rw [mul_left_comm,Nat.mul_div_cancel' pd]] at hl
  have hr := def_lt dvd (one_lt_pow₀ hp.one_lt pe.ne')
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add hl hr)
  simp only [sigma_one_apply]
  let S := (n/p).divisors.image (p * ·)
  have sub : n.divisors ⊆ S ∪ (n / p^e).divisors := by
    intro d hd
    have div := (Nat.mem_divisors.mp hd).1
    rw [mem_union]
    by_cases hit : p ∣ d
    · obtain ⟨q,rfl⟩ := hit
      exact .inl (mem_image.mpr ⟨q,Nat.mem_divisors.mpr
        ⟨(Nat.dvd_div_iff_mul_dvd pd).mpr div,(Nat.div_pos (Nat.le_of_dvd hn pd) hp.pos).ne'⟩,rfl⟩)
    · have co := (hp.coprime_iff_not_dvd.mpr hit).symm.pow_right e
      have div' : d ∣ (n / p^e) * p^e := by rwa [Nat.div_mul_cancel dvd]
      exact .inr (Nat.mem_divisors.mpr ⟨co.dvd_of_dvd_mul_right div',
        (Nat.div_pos (Nat.le_of_dvd hn dvd) (pow_pos hp.pos _)).ne'⟩)
  have total : ∑ i ∈ S, i = p * ∑ i ∈ (n/p).divisors, i := by
    unfold S
    rw [sum_image (by exact fun _ _ _ _ eq => Nat.mul_left_cancel hp.pos eq),mul_sum]
  rw [← total]
  refine (sum_le_sum_of_subset sub).trans ?_
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
  simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i := 1) hp

private lemma sigma_formula {a b c n : ℕ}
    (eq : n = 3^3*7^a*13^2*23^b*29^c)
    (h₀ : Nat.Coprime (3^3) (7^a)) (h₁ : Nat.Coprime (3^3*7^a) (13^2))
    (h₂ : Nat.Coprime (3^3*7^a*13^2) (23^b)) (h₃ : Nat.Coprime (3^3*7^a*13^2*23^b) (29^c)) :
    σ 1 n = 40 * (∑ i ∈ range (a+1), 7^i) * 183 * (∑ i ∈ range (b+1), 23^i) *
      (∑ i ∈ range (c+1), 29^i) := by
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime h₃,
    isMultiplicative_sigma.map_mul_of_coprime h₂,isMultiplicative_sigma.map_mul_of_coprime h₁,
    isMultiplicative_sigma.map_mul_of_coprime h₀,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 23),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 29)]
  norm_num [sum_range_succ]

private lemma sigma_1 : σ 1 (B*1) = 42163200 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 1) (n := B*1)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_7 : σ 1 (B*7) = 300412800 := by
  exact (sigma_formula (a := 2) (b := 1) (c := 1) (n := B*7)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_23 : σ 1 (B*23) = 971510400 := by
  exact (sigma_formula (a := 1) (b := 2) (c := 1) (n := B*23)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_29 : σ 1 (B*29) = 1224138240 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 2) (n := B*29)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_529 : σ 1 (B*529) = 22346496000 := by
  exact (sigma_formula (a := 1) (b := 3) (c := 1) (n := B*529)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_667 : σ 1 (B*667) = 28206185280 := by
  exact (sigma_formula (a := 1) (b := 2) (c := 2) (n := B*667)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_841 : σ 1 (B*841) = 35501414400 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 3) (n := B*841)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 63 ≤ p) : ¬p ∣ B := by
  unfold B
  rw [show 169 = 13*13 by rfl]
  simp only [hp.dvd_mul]
  rintro ((((h|h)|(h|h))|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

private lemma extend {p q b : ℕ} (pp : p.Prime) (qq : q.Prime) (q_lt : q < p)
    (n : ¬ p ∣ b) : ¬ p ∣ b*q := by
  rw [pp.dvd_mul]
  exact not_or.mpr ⟨n,fun d => q_lt.not_ge (Nat.le_of_dvd qq.pos d)⟩

private lemma proper {m n : ℕ} (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (d : m ∣ n) (h : m < n) : σ 1 m < 2*m := by
  have v := prim _ (Nat.mem_properDivisors.mpr ⟨d,h⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
  exact Nat.add_lt_add_right v _
private lemma quad (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have pair (x y : ℕ) : 4*x*y ≤ (x+y)^2 := by
    have v : (4:ℤ)*x*y ≤ ((x:ℤ)+y)^2 := by nlinarith [sq_nonneg ((x : ℤ)-y)]
    exact_mod_cast v
  calc
    256*(a*b*c*d) = 16*((4*a*b)*(4*c*d)) := by ring
    _ ≤ 16*((a+b)^2*(c+d)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair a b) (pair c d))
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (pair (a+b) (c+d)) _
    _ = (a+b+c+d)^4 := by ring

private lemma amgm {p q r s a : ℕ}
    (h : a*(p*q*r+p*q*s+p*r*s+q*r*s) < p*q*r*s) :
    (4*a)^4 < p*q*r*s := by
  let t := p*q*r*s
  let u := p*q*r+p*q*s+p*r*s+q*r*s
  have ag : 256*t^3 ≤ u^4 := by
    unfold u t
    convert quad (p*q*r) (p*q*s) (p*r*s) (q*r*s) using 1
    ring
  have lt : (4*a)^4*t^3 < t*t^3 := by
    calc
      (4*a)^4*t^3 = a^4*(256*t^3) := by ring
      _ ≤ a^4*u^4 := Nat.mul_le_mul_left _ ag
      _ = (a*u)^4 := by rw [mul_pow]
      _ < t^4 := Nat.pow_lt_pow_left h (by decide)
      _ = t*t^3 := by ring
  exact Nat.lt_of_mul_lt_mul_right lt

-- For a deficient product C*p*q*r*s the reciprocal sum is less than
-- the relative shortfall of the prefix divisor sum from 2*C.
private lemma mass {C a L p q r s n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 63 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1)) (limit : 10^21 ≤ C*(4*a)^4*(L+1))
    (lp : 0 < L) (eq : n = C*p*q*r*s*m) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : m ≤ L := by
  by_contra! bad
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have d := proper prim (show C*p*q*r*s ∣ n from ⟨m,eq⟩)
    (by rw [eq]; exact lt_mul_of_one_lt_right (by positivity) (by omega))
  have c₁ := (pp.coprime_iff_not_dvd.mpr (cp pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (cp pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (cp pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (cp ps (by omega)))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp] at d
  have lower : a*(p*q*r+p*q*s+p*r*s+q*r*s) < p*q*r*s := by
    suffices 2*C*(a*(p*q*r+p*q*s+p*r*s+q*r*s)) < 2*C*(p*q*r*s) from
      Nat.lt_of_mul_lt_mul_left this
    have ex : p*q*r*s+(p*q*r+p*q*s+p*r*s+q*r*s) ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
      clear * - p q r s
      ring_nf
      omega
    have h := Nat.mul_le_mul weight ex
    have v := Nat.mul_lt_mul_of_pos_right d (Nat.succ_pos a)
    linarith only [h,v]
  have aux := Nat.mul_le_mul (Nat.mul_le_mul_left C (amgm lower).le) bad
  rw [eq,show C*p*q*r*s = C*(p*q*r*s) by ring] at lt
  exact lt.not_ge (limit.trans aux)

private lemma reach {C H p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 63 ≤ x → ¬x ∣ C)
    (a : Covers C.divisors 19 H) (hl : 20000000 ≤ H)
    (lp : p ≤ 1000000) (small : s ≤ 57000000) : Covers (C*p*q*r*s).divisors 19 (H*p*q*r*s) := by
  have poq := pq.pos
  have por := pr.pos
  have np := cp pp hp
  have nq := extend pq pp hpq (cp pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (cp pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (cp ps (by omega))))
  have b := dilate bp pp np (by omega) a
  have h₀ := Nat.mul_le_mul hl hp
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.le_mul_of_pos_right (H*p) poq
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.le_mul_of_pos_right (H*p*q) por
  exact dilate (by positivity) ps ns (by omega) d

private lemma bound_by_power {n t m p q r s k e H : ℕ} (pos : 0 < n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (eq : σ 1 n = 2*n+t)
    (eqm : n = B*p*q*r*s*m) (pk : k.Prime) (ep : 0 < e) (dvd : k^e ∣ n)
    (cost : 2*B*m ≤ H*k^e) : t ≤ H*p*q*r*s := by
  have lt := excess_bound pos pk ep dvd prim
  rw [eq] at lt
  have h : t ≤ 2*(n/k^e) := by clear * - lt; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pk.pos e)
  calc
    t*k^e ≤ (2*(n/k^e))*k^e := Nat.mul_le_mul_right _ h
    _ = 2*B*m*(p*q*r*s) := by rw [mul_assoc,Nat.div_mul_cancel dvd,eqm]; ring
    _ ≤ H*k^e*(p*q*r*s) := Nat.mul_le_mul_right _ cost
    _ = H*p*q*r*s*k^e := by ring

private def BaseMultiplier (d : ℕ) := d = 1 ∨ d = 23 ∨ d = 29 ∨ d = 529 ∨ d = 667 ∨ d = 841

private lemma bounded_multiplier {a b : ℕ} (h : 23^a*29^b ≤ 2348) : BaseMultiplier (23^a*29^b) := by
  have l : a < 3 := by
    by_contra! n
    have w := (Nat.pow_le_pow_right (show 0 < 23 by decide) n).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 29^b by positivity))
    omega
  have r : b < 3 := by
    by_contra! n
    have w := (Nat.pow_le_pow_right (show 0 < 29 by decide) n).trans
      (Nat.le_mul_of_pos_left _ (show 0 < 23^a by positivity))
    omega
  unfold BaseMultiplier
  revert h
  interval_cases a <;> interval_cases b <;> decide

private lemma gap {d v t : ℕ} (h : BaseMultiplier d) (cop : Nat.Coprime B v)
    (eq : σ 1 (B*d*v) = 2*(B*d*v)+t) (pos : 0 < t) : 19 ≤ t := by
  have c : Nat.Coprime (B*d) v := cop.mul_left ((cop.pow_left 2).coprime_dvd_left (by
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
  rw [isMultiplicative_sigma.map_mul_of_coprime c] at eq
  have bound (g : ℕ) (hg : 19 ≤ g) (hb : g ∣ B) (hs : g ∣ σ 1 (B*d)) : 19 ≤ t := by
    have dw := dvd_mul_of_dvd_left hs (σ 1 v)
    rw [eq] at dw
    have db : g ∣ 2*(B*d*v) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _) _
    exact hg.trans (Nat.le_of_dvd pos ((Nat.dvd_add_iff_right db).mpr dw))
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound 27 (by decide) (by decide) (by rw [sigma_1]; decide)
  · exact bound 63 (by decide) (by decide) (by rw [sigma_23]; decide)
  · exact bound 117 (by decide) (by decide) (by rw [sigma_29]; decide)
  · exact bound 27 (by decide) (by decide) (by rw [sigma_529]; decide)
  · exact bound 273 (by decide) (by decide) (by rw [sigma_667]; decide)
  · exact bound 27 (by decide) (by decide) (by rw [sigma_841]; decide)

private def Tail (P m : ℕ) := m = 1 ∨ ∃ k, Nat.Prime k ∧ 95 ≤ k ∧ k ∣ P ∧ k ∣ m

private lemma Tail.mul {a b p q : ℕ} (u : Tail p a) (v : Tail q b) : Tail (p*q) (a*b) := by
  rcases u with rfl|⟨k,pk,l,d,e⟩
  · rcases v with rfl|⟨k,pk,l,d,e⟩
    · exact .inl rfl
    · exact .inr ⟨k,pk,l,dvd_mul_of_dvd_right d _,dvd_mul_of_dvd_right e _⟩
  exact .inr ⟨k,pk,l,dvd_mul_of_dvd_left d _,dvd_mul_of_dvd_left e _⟩

private lemma extra {p i : ℕ} (pp : p.Prime) (hp : 95 ≤ p) (hi : 0 < i) :
    ∃ a, p^i = p*a ∧ Tail p a := by
  cases i with
  | zero => omega
  | succ i =>
    refine ⟨p^i,pow_succ' _ _,?_⟩
    cases i with
    | zero => exact .inl rfl
    | succ i => exact .inr ⟨p,pp,hp,dvd_refl _,dvd_pow_self _ (Nat.succ_ne_zero _)⟩

private lemma choice {p q r s a b i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 95 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : 0 < i)
    (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) : ∃ c d u,
    3^3*(7^1*(13^2*(23^a*(29^b*(p^i*(q^j*(r^k*s^l))))))) = B*p*q*r*s*((23^c*29^d)*u) ∧
    Nat.Coprime B (p*q*r*s*u) ∧ Tail (p*q*r*s) u := by
  obtain ⟨x,ex,hx⟩ := extra pp (by omega) hi
  obtain ⟨y,ey,hy⟩ := extra pq (by omega) hj
  obtain ⟨z,ez,hz⟩ := extra pr (by omega) hk
  obtain ⟨w,ew,hw⟩ := extra ps (by omega) hl
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨c,d,x*y*z*w,?_,?_,((hx.mul hy).mul hz).mul hw⟩
  · rw [ex,ey,ez,ew,pow_add (23 : ℕ) 1 c,pow_add (29 : ℕ) 1 d]
    unfold B; ring
  have cop : Nat.Coprime B (p^i*q^j*r^k*s^l) := by
    have c₁ := (pp.coprime_iff_not_dvd.mpr (coprime_B pp (by omega))).symm
    have c₂ := (pq.coprime_iff_not_dvd.mpr (coprime_B pq (by omega))).symm
    have c₃ := (pr.coprime_iff_not_dvd.mpr (coprime_B pr (by omega))).symm
    have c₄ := (ps.coprime_iff_not_dvd.mpr (coprime_B ps (by omega))).symm
    exact (((c₁.pow_right i).mul_right (c₂.pow_right j)).mul_right (c₃.pow_right k)).mul_right
      (c₄.pow_right l)
  rw [ex,ey,ez,ew,show p*x*(q*y)*(r*z)*(s*w) = p*q*r*s*(x*y*z*w) by ring] at cop
  exact cop

private lemma lower {p q r s a b f i j k l n : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 63 ≤ p)
    (hf : 1 ≤ f) (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : 0 < i) (hj : 0 < j)
    (e : n = 3^3*(7^f*(13^2*(23^a*(29^b*(p^i*(q^j*(r^k*s^l))))))))
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : f = 1 ∧ 95 ≤ p := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i from hi)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j from hj)
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have e' : n = B*7^x*p*(q*(23^y*29^z*p^u*q^v*r^k*s^l)) := by
    rw [e]; simp only [pow_add,pow_one]; unfold B; ring
  have h : σ 1 (B*7^x*p) < 2*(B*7^x*p) := proper prim ⟨_,e'⟩ (by
    rw [e']; exact lt_mul_of_one_lt_right (by unfold B; positivity)
      (one_lt_mul_of_lt_of_le pq.one_lt (by exact Nat.succ_le_of_lt (by positivity))))
  cases x with
  | zero =>
    rw [pow_zero,mul_one,isMultiplicative_sigma.map_mul_of_coprime
      (pp.coprime_iff_not_dvd.mpr (coprime_B pp hp)).symm,sigma_prime pp,
      show σ 1 B = 42163200 by simpa using sigma_1] at h
    exact ⟨rfl,by unfold B at h; omega⟩
  | succ x =>
    rw [pow_succ',← mul_assoc B] at e'
    have u : B*7*p ∣ n := ⟨7^x*(q*(23^y*29^z*p^u*q^v*r^k*s^l)),by rw [e'];ring⟩
    have w : B*7 < n := lt_of_lt_of_le (lt_mul_of_one_lt_right (by decide) pp.one_lt)
      (Nat.le_of_dvd (by rw [e']; unfold B; positivity) u)
    have g := proper prim ((dvd_mul_right _ _).trans u) w
    rw [sigma_7] at g
    exact False.elim ((by decide : ¬ 300412800 < 2*(B*7)) g)

private lemma cost {d u p q r s n t : ℕ} (ps : s.Prime) (ls : 95 ≤ s) (pos : 0 < n)
    (eq : σ 1 n = 2*n+t) (eqm : n = B*p*q*r*s*(d*u)) (ms : d*u ≤ 2348)
    (prim : ∀ a ∈ n.properDivisors, a.Deficient) (hd : BaseMultiplier d) (ht : Tail (p*q*r*s) u) :
    t ≤ 20000000*p*q*r*s ∨ (d = 667 ∧ t ≤ 36000000*p*q*r*s) := by
  have from_power (x e : ℕ) (px : x.Prime) (he : 0 < e) (h : x^e ∣ B*d)
      (cost : 2*B*(d*u) ≤ 20000000*x^e) : t ≤ 20000000*p*q*r*s := by
    have dh : x^e ∣ n := by
      rw [eqm,show B*p*q*r*s*(d*u) = B*d*(p*q*r*s*u) by ring]
      exact dvd_mul_of_dvd_left h _
    exact bound_by_power pos prim eq eqm px he dh cost
  rcases ht with rfl|⟨x,px,l,dx,du⟩
  · have ds : s^1 ∣ n := by
      rw [pow_one,eqm]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rcases hd with h|h|h|h|h|h
    · exact .inl (bound_by_power pos prim eq eqm ps (by decide) ds
        (by rw [h,pow_one]; unfold B; omega))
    · exact .inl (from_power 23 2 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
    · exact .inl (from_power 29 2 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
    · exact .inl (from_power 23 3 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
    · have dv : 29^2 ∣ n := by
        rw [eqm,show B*p*q*r*s*(d*1) = B*d*(p*q*r*s) by ring,h]
        exact dvd_mul_of_dvd_left (by decide) _
      exact .inr ⟨h,bound_by_power pos prim eq eqm (by decide : Nat.Prime 29)
        (by decide) dv (by rw [h]; decide)⟩
    · exact .inl (from_power 29 3 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
  · have dv : x^2 ∣ n := by
      rw [eqm,show B*p*q*r*s*(d*u) = B*d*((p*q*r*s)*u) by ring,pow_two]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul dx du) _
    exact .inl (bound_by_power pos prim eq eqm px (by decide) dv
      (by have h := Nat.pow_le_pow_left l 2; clear * - ms h; unfold B; omega))

private lemma no_weird {n p q r s a b f i j k l : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hf : 1 ≤ f) (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (e : n = 3^3*(7^f*(13^2*(23^a*(29^b*(p^i*(q^j*(r^k*s^l))))))))
    (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  obtain ⟨rfl,h95⟩ := lower pp pq pr ps hp hf ha hb hi hj e prim
  obtain ⟨c,d,u,ec,cop,ht⟩ := choice pp pq pr ps h95 hpq hqr hrs ha hb hi hj hk hl
  let m := 23^c*29^d
  have eqm : n = B*p*q*r*s*(m*u) := e.trans ec
  have div : B*p*q*r*s ∣ n := ⟨m*u,eqm⟩
  have le := Nat.le_of_dvd pos div
  have bp : 0 < B := by decide
  have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h95)
    (h95.trans hpq.le)) ((h95.trans hpq.le).trans hqr.le)
  have bound : s ≤ 57000000 := by
    have h := (Nat.mul_le_mul_right s bot).trans_lt (le.trans_lt lt)
    clear * - h; unfold B at h; omega
  have lp : p ≤ 1000000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h.le)
      (h.le.trans hpq.le)) (h.le.trans (hpq.le.trans hqr.le)))
      (h.le.trans (hpq.le.trans (hqr.le.trans hrs.le)))
    exact (show 10^21 ≤ B*1000000*1000000*1000000*1000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  have ms : m*u ≤ 2348 := mass (a := 94) pp pq pr ps hp hpq hqr hrs bp coprime_B
    (by rw [show σ 1 B = 42163200 by simpa using sigma_1]; decide)
    (by decide) (by decide) eqm lt prim
  have pu : 0 < u := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero,mul_zero] at eqm; omega)
  have hd : BaseMultiplier m := bounded_multiplier ((Nat.le_mul_of_pos_right _ pu).trans ms)
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t; unfold t; omega
  have low : 19 ≤ t := by
    have ex : n = B*m*(p*q*r*s*u) := by rw [eqm]; ring
    rw [ex] at eq
    exact gap hd cop eq (by clear * - ab t; unfold t; omega)
  have ds : s^1 ∣ n := by
    rw [pow_one,eqm]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have strict : t < n := by
    have v := excess_bound pos ps (by decide : 0 < 1) ds prim
    rw [eq,pow_one] at v
    have low := Nat.mul_le_mul_left (n/s) (show 3 ≤ s by clear * - hp hpq hqr hrs; omega)
    have g : n/s*s ≤ n := Nat.div_mul_le_self n s
    clear * - v low g pos
    omega
  have reached : Reaches n.divisors t := by
    rcases cost ps (((h95.trans hpq.le).trans hqr.le).trans hrs.le) pos eq eqm ms prim hd ht with
      v|⟨hm,v⟩
    · exact (reach pp pq pr ps hp hpq hqr hrs bp coprime_B base_interval
        le_rfl lp bound t low v).mono (Nat.divisors_subset_of_dvd pos.ne' div)
    · have cp {x : ℕ} (px : x.Prime) (hx : 63 ≤ x) : ¬x ∣ B*23 := by
        rw [px.dvd_mul]
        exact not_or.mpr ⟨coprime_B px hx,fun h => hx.not_gt
          ((Nat.le_of_dvd (by decide) h).trans_lt (by decide))⟩
      have d' : B*23*p*q*r*s ∣ n := ⟨29*u,by rw [eqm,hm]; ring⟩
      exact (reach pp pq pr ps hp hpq hqr hrs (by decide) cp extra_interval
        (by decide) lp bound t low v).mono (Nat.divisors_subset_of_dvd pos.ne' d')
  obtain ⟨S,hS,hs⟩ := reached
  have sub : S ⊆ n.properDivisors := by
    intro d hd
    have d₀ := (Nat.mem_divisors.mp (hS hd)).1
    have d₁ := single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    rw [hs] at d₁
    exact Nat.mem_properDivisors.mpr ⟨d₀,d₁.trans_lt strict⟩
  apply weird.2
  refine ⟨pos,n.properDivisors \ S,sdiff_subset,?_⟩
  have add := sum_sdiff sub (f := fun i : ℕ => i)
  rw [hs] at add
  clear * - add ab
  unfold t at add
  omega

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro xs ys h
  obtain ⟨slots,tail,len⟩ := h
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,⟨s,l⟩,rfl⟩ := List.length_eq_four.mp len
  rcases tail with ⟨hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,hs,_,ps,_,hl,_⟩
  cases slots
  rename_i h₁ slots
  cases slots
  rename_i h₂ slots
  cases slots
  rename_i h₃ slots
  cases slots
  rename_i h₄ slots
  cases slots
  rename_i h₅ slots
  cases slots
  intro _
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← h₁.2.1,← h₂.2.1,← h₃.2.1,← h₄.2.1,← h₅.2.1,
    ← h₁.2.2.2 rfl,← h₃.2.2.2 rfl]
  exact no_weird pp pq pr ps hp (by omega) (by omega) (by omega)
    h₂.2.2.1 h₄.2.2.1 h₅.2.2.1 hi hj hk hl rfl
