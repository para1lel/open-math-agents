import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

/- The 41,47 branch of @AndrewRegnier's reduction.

A five-variable AM-GM bound limits the extra multiplier. When 41 or
47 occurs just once the excess is divisible by three. If both repeat,
the prefix sigma and five even successors fix the tail product modulo
233390880976, ruling out each small gap. One extra divisor then suffices
to complete the longer subset-sum interval in that case.
-/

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

private def seed : List ℕ := [1,3,5,9,15,25,27,41,45,47,75,81,123,135,141]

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

private def B : ℕ := 81*25*41*47

private def more : List ℕ :=
  [205,225,235,369,405,423,615,675,705,
   1025,1107,1175,1269,1845,1927,2025,2115,3075,
   3321,3525,3807,5535,5781,6345,9225,9635,10575,
   16605,17343,19035,27675,28905,31725,48175,52029,83025,
   86715,95175,144525,156087,260145,433575,780435,1300725]

set_option maxRecDepth 5000 in
private lemma base_interval (t : ℕ) (ht : t ≤ 3650000) (low : 23 ≤ t ∨ (t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22)) :
    Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 3650000 ≤ chain 23 750 more := by decide +kernel
  have cert : ((mask seed ||| 2^2 ||| 2^7 ||| 2^11 ||| 2^22) &&& (2^751-1)) = 2^751-1 := by
    decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 750) (hl : 23 ≤ u ∨ (u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 22)) :
      Reaches seed.toFinset u := by
    apply mask_sound _ (List.nodup_append.mp hd).2.1
    have bit := congrArg (fun n : ℕ => n.testBit u) cert
    have h : u < 751 := by omega
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] at bit
    rcases bit with (((yes|e)|e)|e)|e <;> first | exact yes | omega
  by_cases small : t ≤ 750
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 23 750 := fun u l r => hseed u r (.inl l)
  exact (grow 23 750 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

-- Dilation gives disjoint blocks, since the new prime does not divide the old product.
private lemma dilate {b p H : ℕ} (bp : 0 < b) (pp : p.Prime) (np : ¬ p ∣ b)
    (room : 23*p + 23 ≤ H) (cov : Covers b.divisors 23 H) :
    Covers (b*p).divisors 23 (H*p) := by
  intro t low high
  have pos := pp.pos
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-23)/p
  have jlo : 23 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 23).trans high)
  let i := 23 + (t-23)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-23) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-23) p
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

private lemma sigma_base : σ 1 B = 7562016 := by
  unfold B
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25*41) 47),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25) 41),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 81 25),
    sigma_prime (by decide : Nat.Prime 41),sigma_prime (by decide : Nat.Prime 47),
    show 81 = 3^4 by rfl,show 25 = 5^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  norm_num [sum_range_succ]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 99 ≤ p) : ¬p ∣ B := by
  unfold B
  rw [show 81 = 3^4 by rfl,show 25 = 5^2 by rfl]
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) (hp.dvd_of_dvd_pow h); omega
  all_goals have := Nat.le_of_dvd (by decide) h; omega

private lemma extend {p q b : ℕ} (pp : p.Prime) (qq : q.Prime) (q_lt : q < p)
    (n : ¬ p ∣ b) : ¬ p ∣ b*q := by
  rw [pp.dvd_mul]
  exact not_or.mpr ⟨n,fun d => q_lt.not_ge (Nat.le_of_dvd qq.pos d)⟩

private lemma proper {m n : ℕ} (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (d : m ∣ n) (h : m < n) : σ 1 m < 2*m := by
  have v := prim _ (Nat.mem_properDivisors.mpr ⟨d,h⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
  exact Nat.add_lt_add_right v _
private lemma sigma_five : σ 1 (B*5) = 38054016 := by
  rw [show B*5 = 81*125*41*47 by rfl]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*125*41) 47),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*125) 41),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 81 125),
    sigma_prime (by decide : Nat.Prime 41),sigma_prime (by decide : Nat.Prime 47),
    show 81 = 3^4 by rfl,show 125 = 5^3 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  norm_num [sum_range_succ]

private lemma coprime_five {p : ℕ} (hp : p.Prime) (lp : 99 ≤ p) : ¬p ∣ B*5 := by
  rw [hp.dvd_mul]
  exact not_or.mpr ⟨coprime_B hp lp,fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega)⟩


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

private lemma quint (a b c d x : ℕ) : 3125*(a*b*c*d*x) ≤ (a+b+c+d+x)^5 := by
  have h (s : ℕ) : 3125*s^4*x ≤ 256*(s+x)^5 := by
    have g (u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) : 3125*u^4*v ≤ 256*(u+v)^5 := by
      rw [← sub_nonneg, show 256*(u+v)^5-3125*u^4*v =
        (u-4*v)^2*(256*u^3 + 203*u^2*v + 88*u*v^2 + 16*v^3) by ring]
      positivity
    exact_mod_cast g s x (by positivity) (by positivity)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 256)
  calc
    256*(3125*(a*b*c*d*x)) = 3125*(256*(a*b*c*d))*x := by ring
    _ ≤ 3125*(a+b+c+d)^4*x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (quad a b c d))
    _ ≤ 256*(a+b+c+d+x)^5 := h _

private lemma amgm {p q r s z a : ℕ}
    (h : a*(p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z) < p*q*r*s*z) :
    (5*a)^5 < p*q*r*s*z := by
  let t := p*q*r*s*z
  let u := p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z
  have ag : 3125*t^4 ≤ u^5 := by
    unfold u t
    convert quint (p*q*r*s) (p*q*r*z) (p*q*s*z) (p*r*s*z) (q*r*s*z) using 1
    ring
  have lt : (5*a)^5*t^4 < t*t^4 := by
    calc
      (5*a)^5*t^4 = a^5*(3125*t^4) := by ring
      _ ≤ a^5*u^5 := Nat.mul_le_mul_left _ ag
      _ = (a*u)^5 := by rw [mul_pow]
      _ < t^5 := Nat.pow_lt_pow_left h (by decide)
      _ = t*t^4 := by ring
  exact Nat.lt_of_mul_lt_mul_right lt

-- For a deficient product C*p*q*r*s*z the reciprocal sum is less than
-- the relative shortfall of the prefix divisor sum from 2*C.
private lemma mass {C a L p q r s z n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (pz : z.Prime) (hp : 99 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 99 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1)) (limit : 10^21 ≤ C*(5*a)^5*(L+1))
    (lp : 0 < L) (eq : n = C*p*q*r*s*z*m) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : m ≤ L := by
  by_contra! bad
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have pz' := pz.pos
  have d := proper prim (show C*p*q*r*s*z ∣ n from ⟨m,eq⟩)
    (by rw [eq]; exact lt_mul_of_one_lt_right (by positivity) (by omega))
  have c₁ := (pp.coprime_iff_not_dvd.mpr (cp pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (cp pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (cp pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (cp ps (by omega)))))).symm
  have c₅ := (pz.coprime_iff_not_dvd.mpr (extend pz ps hsz (extend pz pr (by omega)
    (extend pz pq (by omega) (extend pz pp (by omega) (cp pz (by omega))))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₅,sigma_prime pz,
    isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp] at d
  have lower : a*(p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z) < p*q*r*s*z := by
    suffices 2*C*(a*(p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z)) < 2*C*(p*q*r*s*z) from
      Nat.lt_of_mul_lt_mul_left this
    have ex : p*q*r*s*z+(p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z) ≤ (p+1)*(q+1)*(r+1)*(s+1)*(z+1) := by
      clear * - p q r s z
      ring_nf
      omega
    have h := Nat.mul_le_mul weight ex
    have v := Nat.mul_lt_mul_of_pos_right d (Nat.succ_pos a)
    linarith only [h,v]
  have aux := Nat.mul_le_mul (Nat.mul_le_mul_left C (amgm lower).le) bad
  rw [eq,show C*p*q*r*s*z = C*(p*q*r*s*z) by ring] at lt
  exact lt.not_ge (limit.trans aux)


private lemma factor_three {p q r s z m k b : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (pz : z.Prime) (hp : 99 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (pk : k.Prime) (hk : k < 99) (h₃ : 3 ∣ k+1) (split : B = k*b)
    (cop : k.Coprime b) (hm : ¬ k ∣ m) : 3 ∣ σ 1 (B*p*q*r*s*z*m) := by
  have c {x : ℕ} (px : x.Prime) (lk : k < x) : k.Coprime x :=
    (px.coprime_iff_not_dvd.mpr fun d => lk.not_ge (Nat.le_of_dvd pk.pos d)).symm
  have co : k.Coprime (b*p*q*r*s*z*m) :=
    (((((cop.mul_right (c pp (by omega))).mul_right (c pq (by omega))).mul_right
      (c pr (by omega))).mul_right (c ps (by omega))).mul_right (c pz (by omega))).mul_right (pk.coprime_iff_not_dvd.mpr hm)
  rw [split,show k*b*p*q*r*s*z*m = k*(b*p*q*r*s*z*m) by ring,
    isMultiplicative_sigma.map_mul_of_coprime co,sigma_prime pk]
  exact dvd_mul_of_dvd_left h₃ _


private lemma sigma_both : σ 1 (B*1927) = 14586930061 := by
  rw [show B*1927 = 81*25*1681*2209 by rfl,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25*1681) 2209),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25) 1681),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 81 25),
    show 81 = 3^4 by rfl,show 25 = 5^2 by rfl,show 1681 = 41^2 by rfl,show 2209 = 47^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 47)]
  norm_num [sum_range_succ]

-- The inverse of 7519491225 modulo 16 times the odd prefix sum is 209367426249.
private lemma rare {x t : ℕ} (lx : 7519491225*x < 10^21)
    (d : 466781761952 ∣ 2*(7519491225*x)+t)
    (bad : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22) : x = 24023454727 ∨ x = 30867121021 := by
  obtain ⟨k,hk⟩ := d
  have eq : 2*x + 209367426249*t = 466781761952*(209367426249*k-6745492874*x) := by
    omega
  clear hk
  rcases bad with rfl | rfl | rfl | rfl <;> omega

private lemma even_next {x : ℕ} (hx : x.Prime) (l : 99 ≤ x) : 2 ∣ x+1 := by
  have h := hx.eq_two_or_odd
  omega

private lemma twice {n p q r s z t m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (pz : z.Prime) (hp : 99 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (hm : m = 1927) (eqm : n = B*p*q*r*s*z*m) (eq : σ 1 n = 2*n+t) (lt : n < 10^21) :
    t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 := by
  have c {x : ℕ} (px : x.Prime) (lx : 99 ≤ x) : ¬ x ∣ B*m := by
    rw [px.dvd_mul]
    refine not_or.mpr ⟨coprime_B px lx,?_⟩
    have n₁ : ¬x ∣ 41 := fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega)
    have n₂ : ¬x ∣ 47 := fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega)
    rw [hm]
    exact fun d => (px.dvd_mul.mp (show x ∣ 41*47 from d)).elim n₁ n₂
  have c₁ := (pp.coprime_iff_not_dvd.mpr (c pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (c pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (c pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (c ps (by omega)))))).symm
  have c₅ := (pz.coprime_iff_not_dvd.mpr (extend pz ps hsz (extend pz pr (by omega)
    (extend pz pq (by omega) (extend pz pp (by omega) (c pz (by omega))))))).symm
  let S := σ 1 (B*m)
  have shape : S = 14586930061 := by unfold S; rw [hm,sigma_both]
  have vs : σ 1 n = S*(p+1)*(q+1)*(r+1)*(s+1)*(z+1) := by
    rw [eqm,show B*p*q*r*s*z*m = B*m*p*q*r*s*z by ring,
      isMultiplicative_sigma.map_mul_of_coprime c₅,sigma_prime pz,
      isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
      isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
      isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
      isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp]
  have dvd : 466781761952 ∣ σ 1 n := by
    rw [vs,shape]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_refl 14586930061) (even_next pp hp)) (even_next pq (by omega)))
      (even_next pr (by omega))) (even_next ps (by omega))) (even_next pz (by omega))
  have prod : n = 7519491225*(p*q*r*s*z) := by rw [eqm,hm]; unfold B; ring
  rw [eq,prod] at dvd
  rw [prod] at lt
  by_contra! bad
  have h := rare lt dvd (by tauto)
  have u : p ≤ 200 := by
    by_contra! no
    have a : 201 ≤ q := Nat.le_trans no hpq.le
    have b := a.trans hqr.le
    have c := b.trans hrs.le
    have r := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul no a) b) c)
      (c.trans hsz.le)
    omega
  have check : ∀ i ∈ List.range 201, 99 ≤ i → ¬i ∣ 24023454727 ∧ ¬i ∣ 30867121021 := by
    decide +kernel
  have e := check p (List.mem_range.mpr (by omega)) hp
  have dp : p ∣ p*q*r*s*z := by simp only [mul_assoc]; exact dvd_mul_right _ _
  exact h.elim (fun h => e.1 (h ▸ dp)) (fun h => e.2 (h ▸ dp))

private lemma reach {p q r s z : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (pz : z.Prime) (hp : 99 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (small : p ≤ 10000) (smallS : z ≤ 3000000) (t : ℕ) (ht : t ≤ 3650000*p*q*r*s*z) (dv : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    Reaches (B*p*q*r*s*z).divisors t := by
  have bp : 0 < B := by decide
  have pos := pp.pos
  have poq := pq.pos
  have por := pr.pos
  have pos' := ps.pos
  have poz := pz.pos
  by_cases low : t ≤ 3650000
  · exact (base_interval t low (.inr dv)).mono (Nat.divisors_subset_of_dvd (by positivity)
      (by simp only [mul_assoc]; exact dvd_mul_right _ _))
  have np := coprime_B pp hp
  have nq := extend pq pp hpq (coprime_B pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (coprime_B pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (coprime_B ps (by omega))))
  have nz := extend pz ps hsz (extend pz pr (by omega) (extend pz pq (by omega)
    (extend pz pp (by omega) (coprime_B pz (by omega)))))
  have a : Covers B.divisors 23 3650000 := fun u l h => base_interval u h (.inl l)
  have b := dilate bp pp np (by omega) a
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.le_mul_of_pos_right (3650000*p) poq
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.le_mul_of_pos_right (3650000*p*q) por
  have e := dilate (by positivity) ps ns (by omega) d
  have ls := Nat.le_mul_of_pos_right (3650000*p*q*r) pos'
  exact dilate (by positivity) pz nz (by omega) e t (by omega) ht
private lemma bound_by_power {u n t m p q r s z k e : ℕ} (pos : 0 < n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (eq : σ 1 n = 2*n+t)
    (eqm : n = B*p*q*r*s*z*m) (pk : k.Prime) (ep : 0 < e) (dvd : k^e ∣ n)
    (cost : 2*B*m ≤ u*k^e) : t ≤ u*p*q*r*s*z := by
  have lt := excess_bound pos pk ep dvd prim
  rw [eq] at lt
  have h : t ≤ 2*(n/k^e) := by clear * - lt; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pk.pos e)
  calc
    t*k^e ≤ (2*(n/k^e))*k^e := Nat.mul_le_mul_right _ h
    _ = 2*B*m*(p*q*r*s*z) := by rw [mul_assoc,Nat.div_mul_cancel dvd,eqm]; ring
    _ ≤ u*k^e*(p*q*r*s*z) := Nat.mul_le_mul_right _ cost
    _ = u*p*q*r*s*z*k^e := by ring


private def Restricted (w n h : ℕ) := (∃ k e : ℕ, k.Prime ∧ 0 < e ∧ w ≤ k^e ∧ k^e ∣ n) ∨ n ∣ h

private lemma Restricted.mul {w n m a b : ℕ} (u : Restricted w n a) (v : Restricted w m b) :
    Restricted w (n*m) (a*b) := by
  rcases u with ⟨k,e,hk,he,large,d⟩|hn
  · exact .inl ⟨k,e,hk,he,large,dvd_mul_of_dvd_left d _⟩
  rcases v with ⟨k,e,hk,he,large,d⟩|hm
  · exact .inl ⟨k,e,hk,he,large,dvd_mul_of_dvd_right d _⟩
  exact .inr (Nat.mul_dvd_mul hn hm)

private lemma restricted_power {w p e : ℕ} (pp : p.Prime) (hp : w ≤ p^(e+1)) (a : ℕ) :
    Restricted w (p^a) (p^e) := by
  by_cases h : e+1 ≤ a
  · exact .inl ⟨p,e+1,pp,by omega,hp,Nat.pow_dvd_pow _ h⟩
  exact .inr (Nat.pow_dvd_pow _ (by omega))

private lemma restricted {p : ℕ} (pp : p.Prime) (hp : 99 ≤ p) (a : ℕ) :
    Restricted 6500 (p^a) p := by
  simpa only [pow_one] using restricted_power (e := 1) pp
    ((by decide : 6500 ≤ 99^2).trans (Nat.pow_le_pow_left hp 2)) a

private lemma limited {p : ℕ} (pp : p.Prime) (hp : 41 ≤ p) (a : ℕ) :
    Restricted 1681 (p^a) p := by
  simpa only [pow_one] using restricted_power (e := 1) pp (Nat.pow_le_pow_left hp 2) a

private lemma remaining {m : ℕ} (ms : m ≤ 2864) (d : m ∣ 125*41*47)
    (f : 5 ∣ m → m ≤ 905) (e : m ≠ 1927) : m ≤ 235 := by
  have h : ∀ k ∈ List.range 2865, k ∣ 125*41*47 → (5 ∣ k → k ≤ 905) → k ≠ 1927 → k ≤ 235 := by
    decide +kernel
  exact h m (List.mem_range.mpr (by omega)) d f e

set_option maxHeartbeats 600000 in
private lemma no_weird {n p q r s z : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (pz : z.Prime) (hp : 99 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (div : B*p*q*r*s*z ∣ n)
    (repeatBound : Restricted 1681 n (B*p*q*r*s*z*25))
    (res : Restricted 6500 n (B*p*q*r*s*z*(125*41*47))) (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  have le := Nat.le_of_dvd pos div
  have bp : 0 < B := by decide
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have pz' := pz.pos
  have smallP : p ≤ 10000 := by
    by_contra! bad
    have u : 10001 ≤ q := Nat.le_trans bad hpq.le
    have v := u.trans hqr.le
    have w := v.trans hrs.le
    have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left B bad) u) v) w) (w.trans hsz.le)
    exact (show ¬B*10001*10001*10001*10001*10001 < 10^21 by decide)
      (b.trans_lt (le.trans_lt lt))
  have small : z ≤ 3000000 := by
    have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
      (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le))
      (((hp.trans hpq.le).trans hqr.le).trans hrs.le)
    have h := (Nat.mul_le_mul_right z bot).trans_lt (le.trans_lt lt)
    clear * - h
    unfold B at h
    omega
  obtain ⟨m,eqm⟩ := div
  have mp : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at eqm; omega
  have ms : m ≤ 2864 := mass (a := 31) pp pq pr ps pz hp hpq hqr hrs hsz bp coprime_B
    (by rw [sigma_base]; decide) (by decide) (by decide) eqm lt prim
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t
    unfold t
    omega
  have f : 5 ∣ m → m ≤ 905 := by
    rintro ⟨a,ha⟩
    have v : a ≤ 181 := mass (a := 39) pp pq pr ps pz hp hpq hqr hrs hsz
      (by decide : 0 < B*5) coprime_five (by rw [sigma_five]; decide) (by decide) (by decide)
      (show n = B*5*p*q*r*s*z*a by rw [eqm,ha]; ring) lt prim
    clear * - ha v
    omega
  have dv : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 := by
    by_cases both : 41 ∣ m ∧ 47 ∣ m
    · have h : 1927 ∣ m := (show Nat.Coprime 41 47 by decide).mul_dvd_of_dvd_of_dvd both.1 both.2
      exact twice pp pq pr ps pz hp hpq hqr hrs hsz (by omega) eqm eq lt
    have v : 3 ∣ σ 1 (B*p*q*r*s*z*m) := by
      by_cases hit : 41 ∣ m
      · exact factor_three pp pq pr ps pz hp hpq hqr hrs hsz (by decide : Nat.Prime 47)
          (by decide) (by decide) (b := B/47) (by decide) (by decide) (fun d => both ⟨hit,d⟩)
      exact factor_three pp pq pr ps pz hp hpq hqr hrs hsz (by decide : Nat.Prime 41)
        (by decide) (by decide) (b := B/41) (by decide) (by decide) hit
    rw [← eqm,eq,add_comm] at v
    have d : 3 ∣ n := by
      rw [eqm]
      simp only [mul_assoc]
      exact dvd_mul_of_dvd_left (by decide : 3 ∣ B) _
    have z := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right d 2)).mpr v
    clear * - z
    omega
  have bot : 0 < B*p*q*r*s*z := by positivity
  have up : m ≠ 1927 → t ≤ 3650000*p*q*r*s*z := by
    intro ne
    rcases res with ⟨l,f,pl,fp,large,dvd⟩|d
    · apply bound_by_power pos prim eq eqm pl fp dvd
      clear * - ms large
      unfold B
      omega
    rw [eqm] at d
    have ms' := remaining ms (Nat.dvd_of_mul_dvd_mul_left bot d) f ne
    rcases repeatBound with ⟨k,e,pk,ep,large,dvd⟩ | bound
    · apply bound_by_power pos prim eq eqm pk ep dvd
      clear * - ms' large
      unfold B
      omega
    · replace bound := Nat.le_of_dvd (by positivity) bound
      rw [eqm] at bound
      have lm := Nat.le_of_mul_le_mul_left bound (by positivity)
      have ls := ((hp.trans hpq.le).trans hqr.le).trans hrs.le
      have ds : z^1 ∣ n := by rw [eqm,pow_one]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      apply bound_by_power pos prim eq eqm pz (by decide) ds
      clear * - lm ls hsz
      rw [pow_one]
      unfold B
      omega
  have sub : (B*p*q*r*s*z).divisors ⊆ n.divisors :=
    Nat.divisors_subset_of_dvd pos.ne' ⟨m,eqm⟩
  have reaches : Reaches n.divisors t ∧ t < n := by
    by_cases smallT : t ≤ 3650000*p*q*r*s*z
    · have below : 3650000*p*q*r*s*z < B*p*q*r*s*z := by gcongr; decide
      exact ⟨(reach pp pq pr ps pz hp hpq hqr hrs hsz smallP small t smallT dv).mono sub,
        (smallT.trans_lt below).trans_le le⟩
    have em : m = 1927 := by by_contra h; exact smallT (up h)
    have form : n = 7519491225*(p*q*r*s*z) := by rw [eqm,em]; unfold B; ring
    have dp : 47^2 ∣ n := by rw [form]; exact dvd_mul_of_dvd_left (by decide) _
    have ht : t ≤ 6808050*p*q*r*s*z := bound_by_power pos prim eq eqm
      (by decide : Nat.Prime 47) (by decide) dp (by rw [em]; decide)
    have below : 6808050*p*q*r*s*z < n := by
      rw [form,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
      gcongr; decide
    refine ⟨?_,ht.trans_lt below⟩
    let d := 3404025*p*q*r*s*z
    have fresh : d ∉ (B*p*q*r*s*z).divisors := by
      intro mem
      have dvd := (Nat.mem_divisors.mp mem).1
      unfold d at dvd
      simp only [mul_assoc] at dvd
      exact (by decide : ¬3404025 ∣ B) (Nat.dvd_of_mul_dvd_mul_right (by positivity) dvd)
    have hd : d ∈ n.divisors := by
      rw [form]
      unfold d
      simp only [mul_assoc]
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (by decide) (dvd_refl _),by positivity⟩
    have lo : 23 ≤ t-d := by
      unfold d
      simp only [mul_assoc] at smallT ⊢
      have l : 0 < p*q*r*s*z := by positivity
      simp only [mul_assoc] at l
      omega
    have hi : t-d ≤ 3650000*p*q*r*s*z := by
      unfold d
      simp only [mul_assoc] at ht ⊢
      omega
    have h := reach pp pq pr ps pz hp hpq hqr hrs hsz smallP small (t-d) hi (by omega)
    have e : d + (t-d) = t := by omega
    rw [← e]
    exact (h.add fresh).mono (insert_subset hd sub)
  obtain ⟨⟨S,hS,hs⟩,strict⟩ := reaches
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro xs ys h
  obtain ⟨slots,tail,len⟩ := h
  obtain ⟨⟨p,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by intro e; simp [e] at len)
  simp only [List.length_cons,Nat.succ.injEq] at len
  obtain ⟨⟨q,j⟩,⟨r,k⟩,⟨s,l⟩,⟨z,o⟩,rfl⟩ := List.length_eq_four.mp len
  rcases tail with ⟨hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,hs,_,ps,_,hl,hz,_,pz,_,ho,_⟩
  cases slots
  rename_i h₁ slots
  cases slots
  rename_i h₂ slots
  cases slots
  rename_i h₃ slots
  cases slots
  rename_i h₄ slots
  cases slots
  intro _
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← h₁.2.1,← h₂.2.1,← h₃.2.1,← h₄.2.1,
    ← h₁.2.2.2 rfl]
  refine no_weird pp pq pr ps pz hp (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · unfold B
    simp only [mul_assoc]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h₂.2.2.1)
      (Nat.mul_dvd_mul (dvd_pow_self 41 (Nat.ne_of_gt h₃.2.2.1))
      (Nat.mul_dvd_mul (dvd_pow_self 47 (Nat.ne_of_gt h₄.2.2.1))
      (Nat.mul_dvd_mul (dvd_pow_self p hi.ne')
      (Nat.mul_dvd_mul (dvd_pow_self q hj.ne')
      (Nat.mul_dvd_mul (dvd_pow_self r hk.ne') (Nat.mul_dvd_mul (dvd_pow_self s hl.ne') (dvd_pow_self z ho.ne'))))))))
  · have h : Restricted 1681 (3^4) (3^4) := Or.inr (dvd_refl _)
    rw [show B*p*q*r*s*z*25 = 3^4*(5^4*(41*(47*(p*(q*(r*(s*z))))))) by unfold B; ring]
    exact h.mul ((restricted_power (e := 4) (by decide : Nat.Prime 5) (by decide) _).mul
      ((limited (by decide : Nat.Prime 41) (by decide) _).mul
      ((limited (by decide : Nat.Prime 47) (by decide) _).mul
      ((limited pp (by omega) _).mul ((limited pq (by omega) _).mul
      ((limited pr (by omega) _).mul ((limited ps (by omega) _).mul (limited pz (by omega) _))))))))
  have h : Restricted 6500 (3^4) (3^4) := Or.inr (dvd_refl _)
  rw [show B*p*q*r*s*z*(125*41*47) = 3^4*(5^5*(41^2*(47^2*(p*(q*(r*(s*z))))))) by
    unfold B; ring]
  exact h.mul ((restricted_power (e := 5) (by decide : Nat.Prime 5) (by decide) _).mul
    ((restricted_power (e := 2) (by decide : Nat.Prime 41) (by decide) _).mul
    ((restricted_power (e := 2) (by decide : Nat.Prime 47) (by decide) _).mul
    ((restricted pp (by omega) _).mul ((restricted pq (by omega) _).mul
    ((restricted pr (by omega) _).mul ((restricted ps (by omega) _).mul (restricted pz (by omega) _))))))))

