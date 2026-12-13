import OMAReductions.R_oeis_a330532_R1

/-!
# Triangular multiply-perfect numbers via bounded searches on the odd part

Credit to Sudharsan Rajendiran, Jaroslav Krizek, @Ciphore (#112228), and
@AbelCz (note 1260172) for the general finiteness obstacle. The reciprocal
product estimates and prefix extraction adapt @para1lel #276023 and #277072.

Both exceptions and every even perfect number satisfy the conditions.
For the converse write n = 2^a m with m odd. At fixed odd support size J
there are at most J+2 multipliers K to consider. Odd n are bounded directly
by approximating m/σ(m) at an adaptive threshold, with an extra Pell test
when K is odd. For even n with K ≥ 3, first bound 2^a. If large, integer
separation forces a limiting prefix of exact abundancy K/2. A largest
prime replaced by its limiting ratio would divide K, so we include the
largest shared local divisor sum in the threshold. The leftover factor
is a Mersenne prime v. Consecutive factors of twice the triangular number
force v ≤ u+1 for prefix u > 1. This bounds 2^a and a second approximation
bounds m. Recover 2^a by one division, and test triangularity by a square.

The searches remain open. Their outer parameters are J, and in the shared
case also the exponent of a prime dividing K. No uniform bound is assumed.
-/
namespace OMA.R_oeis_a330532_R1_H2_R1
open Finset ArithmeticFunction

/-- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
private lemma product_threshold {ι : Type} (w : ι → ℕ) (A : ℕ) (s : Finset ι)
    (hw : ∀ i ∈ s, 0 < w i) (B : ℕ) (hb : 0 < B) :
    ∃ U, A*B ≤ U ∧ U ≤ (A*B)^(2^s.card) ∧
      A*B*∏ i ∈ s, (if w i ≤ U then w i else 1) ≤ U := by
  classical
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, w i ≤ A*B
    · obtain ⟨i,hi,hi'⟩ := h
      have hwi := hw i hi
      obtain ⟨U,hU,hmax,hprod⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => hw j (mem_of_mem_erase hj)) _ (Nat.mul_pos hb hwi)
      have hstep : A*B ≤ A*(B*w i) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hwi)
      refine ⟨U,hstep.trans hU,hmax.trans ?_,?_⟩
      · have hcard : s.card = (s.erase i).card + 1 := by
          rw [card_erase_of_mem hi];have := card_pos.mpr ⟨i,hi⟩;omega
        rw [hcard,pow_succ',pow_mul]
        exact Nat.pow_le_pow_left (by rw [← mul_assoc,sq];exact Nat.mul_le_mul_left _ hi') _
      · rw [← mul_prod_erase _ _ hi,if_pos (hi'.trans (hstep.trans hU)),← mul_assoc,mul_assoc A B]
        exact hprod
    · push Not at h
      refine ⟨A*B,le_rfl,Nat.le_self_pow (by positivity) _,?_⟩
      rw [prod_eq_one (fun i hi => if_neg (h i hi).not_ge),mul_one]

private lemma mc_block_ratio {p i : ℕ} (hp : Nat.Prime p) :
    0 < sigma 1 (p^i) ∧ p^i ≤ sigma 1 (p^i) ∧
    ((p^i : ℕ) : ℚ) / sigma 1 (p^i) - ((p-1 : ℕ) : ℚ) / p =
      1 / ((p : ℚ) * sigma 1 (p^i)) := by
  have hp0 := hp.pos
  have ha : p^i ≤ sigma 1 (p^i) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]
    exact Nat.le_add_left _ _
  have hs : 0 < sigma 1 (p^i) := lt_of_lt_of_le (pow_pos hp0 i) ha
  have hg : sigma 1 (p^i) * (p-1) + 1 = p^i * p := by
    rw [sigma_one_apply_prime_pow hp, ← pow_succ]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp0)] using geom_sum_mul_add (p-1) (i+1)
  have he : (sigma 1 (p^i) : ℚ) * ((p-1 : ℕ) : ℚ) + 1 = ((p^i : ℕ) : ℚ) * p := by
    exact_mod_cast hg
  refine ⟨hs, ha, ?_⟩
  field_simp
  linarith only [he]

private lemma mc_mul_error {x y a b e f : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-a| ≤ e) (hb : |y-b| ≤ f) :
    |x*y-a*b| ≤ e+f := by
  calc
    |x*y-a*b| ≤ |x*y-a*y| + |a*y-a*b| := abs_sub_le _ _ _
    _ = |x-a| * y + a * |y-b| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg ha]
    _ ≤ e+f := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans hx)
      ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hb)


/-- Odd approximate numerator means that no limiting factor (p−1)/p was
used. The only remaining errors then all have the same sign. -/
private lemma merge_order {x y a b X Y A B : ℕ}
    (ha : 0 < a) (hA : 0 < A) (hy : 0 < y) (hY : 0 < Y)
    (hl : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b))
    (hr : Odd X → A*Y ≤ X*B ∧ (A*Y=X*B → Y=B))
    (ho : Odd (x*X)) : (a*A)*(y*Y) ≤ (x*X)*(b*B) ∧
        ((a*A)*(y*Y)=(x*X)*(b*B) → y*Y=b*B) := by
  obtain ⟨h₁,e₁⟩ := hl (ho.of_dvd_nat (dvd_mul_right _ _))
  obtain ⟨h₂,e₂⟩ := hr (ho.of_dvd_nat (dvd_mul_left _ _))
  rw [mul_mul_mul_comm a A y Y,mul_mul_mul_comm x X b B]
  refine ⟨Nat.mul_le_mul h₁ h₂,fun he => ?_⟩
  have el : a*y=x*b := h₁.eq_or_lt.resolve_right fun h =>
    (Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hA hY)).not_ge
      (le_trans (Nat.mul_le_mul_left _ h₂) he.ge)
  have er : A*Y=X*B := by
    rw [← el] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hy) he
  rw [e₁ el,e₂ er]

private lemma super_local {p e U : ℕ} (hp : p.Prime) (ho : Odd p) (he : e ≠ 0) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ y ∣ p^e*sigma 1 (p^e) ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) ∧
      (Odd x → p^e*y ≤ x*sigma 1 (p^e) ∧ (p^e*y=x*sigma 1 (p^e) → y=sigma 1 (p^e))) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,heq⟩ := mc_block_ratio (i := e) hp
  by_cases h : sigma 1 (p^e) ≤ U
  · have h₁ : p ≤ U := (Nat.le_self_pow he p).trans (ha.trans h)
    refine ⟨p^e,_,hsp,ha,dvd_mul_left _ _,?_,?_,fun _ => ⟨le_rfl,fun _ => rfl⟩⟩
    · simp only [if_pos h₁,if_pos h];exact Nat.le_mul_of_pos_left _ hp0
    · rw [sub_self,abs_zero];positivity
  by_cases h₁ : p ≤ U
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,dvd_mul_of_dvd_left (dvd_pow_self _ he) _,by simp [h,h₁],?_,?_⟩
    · rw [abs_sub_comm,heq,abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast (le_of_not_ge h).trans (Nat.le_mul_of_pos_left _ hp0)
    · intro heven
      rw [Nat.odd_iff] at ho heven
      omega
  refine ⟨1,1,Nat.one_pos,le_rfl,one_dvd _,by simp [h,h₁],?_,?_⟩
  · have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [heq,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h₁))
  · intro _
    rw [mul_one,one_mul]
    refine ⟨ha,fun heq => False.elim ?_⟩
    rw [sigma_one_apply_prime_pow hp,sum_range_succ] at heq
    have h1 : 1 ≤ ∑ i ∈ range e, p^i := by
      simpa using single_le_sum (f:=fun i => p^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.pos_of_ne_zero he))
    omega

private lemma super_product {m U : ℕ} (hm : 0 < m) (ho : Odd m) (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ m*sigma 1 m ∧ Y ≤ ∏ p ∈ m.primeFactors,
      (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U ∧
      (Odd X → m*Y ≤ X*sigma 1 m ∧ (m*Y=X*sigma 1 m → Y=sigma 1 m)) := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ a*b ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U ∧
        (Odd X → a*Y ≤ X*b ∧ (a*Y=X*b → Y=b)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by simp⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      obtain ⟨x,y,hy,hxy,hdy,hwy,herr,hord⟩ := super_local hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) he hu
      obtain ⟨X,Y,hY,hXY,hdY,hwY,hErr,hOrd⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,?_,?_,?_,?_⟩
      · rw [prod_insert hps,prod_insert hps,mul_mul_mul_comm (p^_)]
        exact mul_dvd_mul hdy hdY
      · rw [prod_insert hps]; exact Nat.mul_le_mul hwy hwY
      · simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
          Nat.cast_add,Nat.cast_one,add_div]
        obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
        rw [add_comm]
        exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
          (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) herr hErr
      · rw [prod_insert hps,prod_insert hps]
        exact merge_order (pow_pos hp'.pos _) (prod_pos fun q hq => pow_pos
          (Nat.prime_of_mem_primeFactors (hsub (mem_insert_of_mem hq))).pos _) hy hY hord hOrd
  have h := hall m.primeFactors (Subset.refl _)
  have hmp : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  rw [hmp,hsprod] at h
  exact h

-- Adapted from the integral forcing argument of @para1lel (#276023).
private lemma fixed_force92 {a b x y k U D M : ℕ} (hM : 0 < M) (ho : Odd a) (he : M*b=D*a)
    (hD : 0<D) (hy : 0 < y) (hd : y ∣ a*b) (hden : (D*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hb : 0 < b := Nat.pos_of_ne_zero fun h =>
    (Nat.mul_pos hD ho.pos).ne (by rw [← he,h,mul_zero])
  have hex : (a:ℚ)/b = (M:ℚ)/D := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    exact_mod_cast (show a*D=M*b by rw [he,mul_comm])
  rw [hex] at hgap
  have hs : |(D:ℚ)*x-M*y| < 1 := by
    rw [show (D:ℚ)*x-M*y=((x:ℚ)/y-M/D)*(D*y) by field_simp,abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<D*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(D*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : D*x < M*y+1 := by exact_mod_cast (show (D:ℚ)*x<M*y+1 by linarith)
  have h₂ : M*y < D*x+1 := by exact_mod_cast (show (M:ℚ)*y<D*x+1 by linarith)
  have hxy : M*y=D*x := by omega
  have hx : Odd x := by
    have hd' := Nat.mul_dvd_mul_left M hd
    rw [hxy,mul_left_comm M a,he,mul_left_comm a D] at hd'
    exact (ho.mul ho).of_dvd_nat ((Nat.mul_dvd_mul_iff_left hD).mp hd')
  have hab : a*y=x*b := by
    apply Nat.eq_of_mul_eq_mul_left hM
    rw [mul_left_comm M a,hxy,mul_left_comm M x,he,mul_left_comm a D,mul_left_comm x D,mul_comm a x]
  have hyb := (hord hx).2 hab
  exact hyb ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < D*k+1)).trans hden

private lemma fixed92 {m A K M : ℕ} (ho : Odd m) (ha : 0<A) (hk : 0<K) (hm : Odd M)
    (he : M*sigma 1 m=K*A*m) :
    sigma 1 m ≤ (K*A*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (K*A*m.primeFactors.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product ho.pos ho
    (lt_of_lt_of_le (by positivity) hU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  apply le_trans _ hmax
  refine fixed_force92 hm.pos ho he (Nat.mul_pos hk ha) hy hdy ?_ hg hord
  apply le_trans _ hprod
  exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))

-- Adapted from @para1lel #276900 (euler74 and the maximum-removal proof of telescope74).
private lemma euler91 {n : ℕ} (hn : 0 < n) :
    sigma 1 n * (∏ p ∈ n.primeFactors, (p-1)) ≤ n * (∏ p ∈ n.primeFactors, p) := by
  have h : (∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) * (p-1)) ≤
      ∏ p ∈ n.primeFactors, p^n.factorization p * p := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow hpr, ← pow_succ]
    have hg := geom_sum_mul_add (p-1) (n.factorization p+1)
    rw [Nat.sub_add_cancel hpr.one_le] at hg
    omega
  have hs : (∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p)) = sigma 1 n :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn.ne').symm
  have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  rwa [prod_mul_distrib, prod_mul_distrib, hs, hn'] at h

private lemma telescope91 (s : Finset ℕ) (hl : ∀ p ∈ s, 3 ≤ p) :
    2*(∏ p ∈ s, p) ≤ (s.card+2)*(∏ p ∈ s, (p-1)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · let p := s.max' hn
      have hp : p ∈ s := max'_mem _ hn
      have hsub : s ⊆ Icc 3 p := fun q hq => mem_Icc.mpr ⟨hl q hq, le_max' _ _ hq⟩
      have hc := card_le_card hsub
      rw [Nat.card_Icc] at hc
      have hmax : s.card+2 ≤ p := by have := hl p hp; omega
      have hi := ih (s.erase p) (erase_ssubset hp) (fun q hq => hl q (mem_of_mem_erase hq))
      have hs : p*((s.erase p).card+2) ≤ (s.card+2)*(p-1) := by
        rw [card_erase_of_mem hp, show s.card-1+2 = s.card+1 by have := card_pos.mpr hn; omega]
        nlinarith only [hmax, show p-1+1 = p by omega]
      rw [← mul_prod_erase _ _ hp, ← mul_prod_erase _ (fun p => p-1) hp, mul_left_comm 2]
      refine (Nat.mul_le_mul_left p hi).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hs
    · simp [not_nonempty_iff_eq_empty.mp hn]


private lemma multiplier92 {m A K M : ℕ} (ho : Odd m) (ha : 0<A) (hm : M<2*A)
    (he : M*sigma 1 m=K*A*m) : K ≤ m.primeFactors.card+2 := by
  have hl (p) (hp : p ∈ m.primeFactors) : 3 ≤ p := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    omega
  have hpos : 0 < ∏ p ∈ m.primeFactors, (p-1) := prod_pos fun p hp => by have := hl p hp; omega
  have hp := ho.pos
  apply Nat.le_of_mul_le_mul_right _ hpos
  apply Nat.le_of_mul_le_mul_right _ hp
  apply Nat.le_of_mul_le_mul_right _ ha
  calc
    _ = K*A*m*(∏ p ∈ m.primeFactors, (p-1)) := by ring
    _ = M*(sigma 1 m*(∏ p ∈ m.primeFactors, (p-1))) := by rw [← he,mul_assoc]
    _ ≤ 2*A*(m*(∏ p ∈ m.primeFactors,p)) := Nat.mul_le_mul hm.le (euler91 hp)
    _ = 2*(∏ p ∈ m.primeFactors,p)*m*A := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (telescope91 _ hl))

private lemma distance92 {m M K A x y U k : ℕ} (ho : Odd m) (hk : 0<K) (ha : 0<A)
    (he : M*sigma 1 m=K*A*m) (hM : M+1=2*A) (hy : 0<y) (hu : U≤A)
    (hd : (K*k+2)*y ≤ U) (hg : |(x:ℚ)/y - (m:ℚ)/sigma 1 m| ≤ (k:ℚ)/U) :
    K*x=2*y := by
  have hp : 0 < sigma 1 m := sigma_pos_iff.mpr ho.pos
  have hU : 0<U := lt_of_lt_of_le (by positivity) hd
  have hx : (m:ℚ)/sigma 1 m = (M:ℚ)/(K*A) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast (show m*(K*A)=M*sigma 1 m by rw [he,mul_comm m])
  have hq : (M:ℚ)+1=2*A := by exact_mod_cast hM
  have hg' : |(K:ℚ)*x-2*y| < 1 := by
    rw [hx] at hg
    have haux : (K:ℚ)*x-2*y=((x:ℚ)/y - M/((K:ℚ)*A))*(K*y)-y/A := by
      field_simp
      linear_combination (y:ℚ) * hq
    rw [haux]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul,abs_of_pos (by positivity : (0:ℚ)<K*y),abs_of_pos (by positivity : (0:ℚ)<y/A)]
    refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right hg (by positivity))
      (div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℚ)<U) (by exact_mod_cast hu))) ?_
    rw [div_mul_eq_mul_div,← add_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(K*y)+y<U by nlinarith only [hd,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hg'
  have h₁ : K*x < 2*y+1 := by exact_mod_cast (show (K:ℚ)*x<2*y+1 by linarith)
  have h₂ : 2*y < K*x+1 := by exact_mod_cast (show (2:ℚ)*y<K*x+1 by linarith)
  omega

private lemma setup92 {n K : ℕ} (hn : 0<n) (hev : Even n) (he : sigma 1 n=K*n) :
    ∃ a m : ℕ, n=2^a*m ∧ 1 ≤ a ∧ Odd m ∧ (2^(a+1)-1)*sigma 1 m=K*2^a*m := by
  let a := n.factorization 2
  obtain ⟨m,hm⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr (le_refl a)
  have ha : 1 ≤ a := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp
    (by rw [pow_one];exact even_iff_two_dvd.mp hev)
  have ho : Nat.Coprime 2 m := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have hd : 2^(a+1) ∣ n := by
      rw [pow_succ];exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq hm.symm)
    exact Nat.not_succ_le_self _ ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp hd)
  have hg : sigma 1 (2^a) + 1 = 2^(a+1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa only [one_add_one_eq_two, mul_one] using geom_sum_mul_add (1 : ℕ) (a+1)
  refine ⟨a,m,hm,ha,Nat.coprime_two_left.mp ho,?_⟩
  rw [hm,isMultiplicative_sigma.map_mul_of_coprime (ho.pow_left _),← mul_assoc K] at he
  rw [← hg,Nat.add_sub_cancel];exact he

private lemma rest92 {a u v K : ℕ} (ho : Odd (u*v)) (hk : 0<K) (hc : u.Coprime v)
    (he : (2^(a+1)-1)*sigma 1 (u*v)=K*2^a*(u*v)) (hu : 2*sigma 1 u=K*u) :
    (2^(a+1)-1)*sigma 1 v=2^(a+1)*v := by
  have hp := (ho.of_dvd_nat (dvd_mul_right u v)).pos
  rw [isMultiplicative_sigma.map_mul_of_coprime hc] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk hp)
  calc
    K*u*((2^(a+1)-1)*sigma 1 v) = 2*((2^(a+1)-1)*(sigma 1 u*sigma 1 v)) := by rw [← hu];ring
    _ = _ := by rw [he,pow_succ'];ring

-- Adapted from @para1lel #276023, with the approximating factors specified explicitly.
private lemma cut92_local {p e U : ℕ} (hp : p.Prime) (he : e ≠ 0) (hu : 0 < U) :
    let f := sigma 1 (p^e)
    let x := if p ≤ U then (if f ≤ U then p^e else p-1) else 1
    let y := if p ≤ U then (if f ≤ U then f else p) else 1
    0 < y ∧ x ≤ y ∧ y ≤ (if p ≤ U then p else 1)*(if f ≤ U then f else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/f| ≤ 1/(U:ℚ) := by
  dsimp only
  have hp0 := hp.pos
  obtain ⟨hsp,ha,heq⟩ := mc_block_ratio (i := e) hp
  by_cases h : sigma 1 (p^e) ≤ U
  · have h₁ : p ≤ U := (Nat.le_self_pow he p).trans (ha.trans h)
    simp only [if_pos h₁,if_pos h]
    refine ⟨hsp,ha,Nat.le_mul_of_pos_left _ hp0,?_⟩
    rw [sub_self,abs_zero]
    positivity
  by_cases h₁ : p ≤ U
  · simp only [if_pos h₁,if_neg h,mul_one]
    refine ⟨hp0,Nat.sub_le _ _,le_rfl,?_⟩
    rw [abs_sub_comm,heq,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast (le_of_not_ge h).trans (Nat.le_mul_of_pos_left _ hp0)
  simp only [if_neg h₁,if_neg h,mul_one]
  refine ⟨Nat.one_pos,le_rfl,le_rfl,?_⟩
  have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
  rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
  have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
    rw [Nat.cast_sub hp0,Nat.cast_one]
    field_simp
    ring
  have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
  exact le_trans (by linarith only [heq,hdiff,hn] : _ ≤ (1:ℚ)/p)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h₁))

set_option maxHeartbeats 550000 in
private lemma cut92 {m U : ℕ} (ho : Odd m) (hu : 0 < U) :
    let S := m.primeFactors
    let f := fun p => sigma 1 (p^m.factorization p)
    let x := fun p => if p ≤ U then (if f p ≤ U then p^m.factorization p else p-1) else 1
    let y := fun p => if p ≤ U then (if f p ≤ U then f p else p) else 1
    0 < ∏ p ∈ S, y p ∧
      (∏ p ∈ S, y p) ≤ ∏ p ∈ S, (if p ≤ U then p else 1)*(if f p ≤ U then f p else 1) ∧
      |((∏ p ∈ S, x p : ℕ):ℚ)/(∏ p ∈ S, y p : ℕ) - (m:ℚ)/sigma 1 m| ≤ (S.card:ℚ)/U := by
  intro S f x y
  have hm : 0 < m := ho.pos
  have hall (s : Finset ℕ) (hsub : s ⊆ S) :
      0 < ∏ p ∈ s, y p ∧ (∏ p ∈ s, x p) ≤ ∏ p ∈ s, y p ∧
      (∏ p ∈ s, y p) ≤ ∏ p ∈ s, (if p ≤ U then p else 1)*(if f p ≤ U then f p else 1) ∧
      |((∏ p ∈ s, x p : ℕ):ℚ)/(∏ p ∈ s, y p : ℕ) -
        ((∏ p ∈ s, p^m.factorization p : ℕ):ℚ)/(∏ p ∈ s, f p : ℕ)| ≤ (s.card:ℚ)/U := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      have hp : p ∈ m.primeFactors := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      obtain ⟨hy,hxy,hwy,herr⟩ := cut92_local hp' he hu
      obtain ⟨hY,hXY,hwY,hErr⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
        Nat.cast_add,Nat.cast_one,add_div]
      refine ⟨Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,Nat.mul_le_mul hwy hwY,?_⟩
      obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
      rw [add_comm]
      exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
        (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) herr hErr
  obtain ⟨hy,_,hw,herr⟩ := hall S (Subset.refl _)
  have hmp : (∏ p ∈ S, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  have hsprod : (∏ p ∈ S, f p) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  rw [hmp,hsprod] at herr
  exact ⟨hy,hw,herr⟩

private lemma prefix92 {m U K : ℕ} (ho : Odd m)
    (hl : ∀ p ∈ m.primeFactors, p ∣ K → sigma 1 (p^m.factorization p) ≤ U) :
    let S := m.primeFactors
    let f := fun p => sigma 1 (p^m.factorization p)
    let x := fun p => if p ≤ U then (if f p ≤ U then p^m.factorization p else p-1) else 1
    let y := fun p => if p ≤ U then (if f p ≤ U then f p else p) else 1
    K*(∏ p ∈ S, x p) = 2*(∏ p ∈ S, y p) →
      ∃ u v : ℕ, m = u*v ∧ u.Coprime v ∧ 2*sigma 1 u = K*u ∧ u ≤ ∏ p ∈ S, y p := by
  intro S f x y he
  -- A largest limiting prime cannot divide any numerator block.
  have hall (p : ℕ) (hp : p ∈ S) (hpU : p ≤ U) : f p ≤ U := by
    by_contra hpf
    let B := S.filter (fun q => q ≤ U ∧ ¬f q ≤ U)
    have hb : B.Nonempty := ⟨p, mem_filter.mpr ⟨hp, hpU, hpf⟩⟩
    let r := B.max' hb
    obtain ⟨hr, hrU, hrf⟩ := mem_filter.mp (show r ∈ B from B.max'_mem hb)
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hd : r ∣ K*(∏ q ∈ S, x q) := by
      rw [he]
      apply dvd_mul_of_dvd_right
      have hy : y r = r := by simp only [y, if_pos hrU, if_neg hrf]
      exact hy ▸ dvd_prod_of_mem y hr
    have hx := (hrp.dvd_mul.mp hd).resolve_left (fun h => hrf (hl r hr h))
    obtain ⟨q, hq, hdq⟩ := hrp.prime.exists_mem_finset_dvd hx
    have hqp := Nat.prime_of_mem_primeFactors hq
    by_cases hqU : q ≤ U
    · simp only [x, if_pos hqU] at hdq
      by_cases hqf : f q ≤ U
      · rw [if_pos hqf] at hdq
        have heq := (hqp.dvd_iff_eq hrp.ne_one).mp (hrp.dvd_of_dvd_pow hdq)
        exact hrf (heq ▸ hqf)
      · rw [if_neg hqf] at hdq
        have hqr : q ≤ r := le_max' B q (mem_filter.mpr ⟨hq, hqU, hqf⟩)
        exact ((Nat.sub_lt hqp.pos Nat.one_pos).trans_le hqr).not_ge
          (Nat.le_of_dvd (Nat.sub_pos_of_lt hqp.one_lt) hdq)
    · simp only [x, if_neg hqU] at hdq
      exact hrp.not_dvd_one hdq
  let a := fun p : ℕ => p^m.factorization p
  let T := S.filter (· ≤ U)
  have hx : (∏ p ∈ T, a p) = ∏ p ∈ S, x p := by
    unfold T
    rw [prod_filter]
    refine prod_congr rfl fun p hp => ?_
    by_cases h : p ≤ U
    · simp only [x, if_pos h, if_pos (hall p hp h), a]
    · simp only [x, if_neg h]
  have hy : (∏ p ∈ T, f p) = ∏ p ∈ S, y p := by
    unfold T
    rw [prod_filter]
    refine prod_congr rfl fun p hp => ?_
    by_cases h : p ≤ U
    · simp only [y, if_pos h, if_pos (hall p hp h)]
    · simp only [y, if_neg h]
  have hc (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) (hne : p ≠ q) :
      Nat.Coprime (a p) (a q) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ ((Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne))
  refine ⟨∏ p ∈ T, a p, ∏ p ∈ S with ¬p ≤ U, a p, ?_, ?_, ?_, ?_⟩
  · unfold T
    rw [prod_filter_mul_prod_filter_not]
    exact (Nat.prod_factorization_pow_eq_self ho.pos.ne').symm
  · refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨hp, hpU⟩ := mem_filter.mp hp
    obtain ⟨hq, hqU⟩ := mem_filter.mp hq
    exact hc p hp q hq (fun e => hqU (e ▸ hpU))
  · have hs : sigma 1 (∏ p ∈ T, a p) = ∏ p ∈ T, f p :=
      isMultiplicative_sigma.map_prod a T fun p hp q hq =>
        hc p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
    rw [hs, hx, hy]
    exact he.symm
  · rw [← hy]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
    unfold f a
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1),
      sum_range_succ]
    exact Nat.le_add_left _ _

private lemma recover92 {m K a : ℕ} (ho : Odd m) (he : (2^(a+1)-1)*sigma 1 m=K*2^a*m) :
    0<2*sigma 1 m-K*m ∧ sigma 1 m/(2*sigma 1 m-K*m)=2^a ∧
    (2*sigma 1 m-K*m)*2^a=sigma 1 m := by
  have hp : 0<sigma 1 m := sigma_pos_iff.mpr ho.pos
  have ha : 0<2^a := by positivity
  have eq : (2*sigma 1 m-K*m)*2^a=sigma 1 m := by
    rw [Nat.sub_mul,show 2*sigma 1 m*2^a=2^(a+1)*sigma 1 m by ring,
      show K*m*2^a=K*2^a*m by ring,← he, Nat.sub_mul,one_mul,pow_succ']
    have := Nat.le_mul_of_pos_left (sigma 1 m) (by omega : 0<2*2^a)
    omega
  have hd := Nat.pos_of_ne_zero (left_ne_zero_of_mul
    (show (2*sigma 1 m-K*m)*2^a ≠ 0 by rw [eq]; exact hp.ne'))
  refine ⟨hd,?_,eq⟩
  exact Nat.div_eq_of_eq_mul_right hd eq.symm

-- The proper-divisor argument follows Aaron Anderson's Euclid–Euler proof
-- in Mathlib Archive/Wiedijk100Theorems/PerfectNumbers.lean.
private lemma prime_tail92 {a v : ℕ} (ha : 1 ≤ a) (hv : 0 < v)
    (he : (2 ^ (a + 1) - 1) * sigma 1 v = 2 ^ (a + 1) * v) :
    v.Prime ∧ 2 ^ (a + 1) = v + 1 := by
  let m := 2 ^ (a + 1) - 1
  let t := ∑ d ∈ v.properDivisors, d
  have hpow : 2 ^ 2 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : 2 ^ (a + 1) = m + 1 := by unfold m; omega
  have hm1 : 1 < m := by omega
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at he
  change m * (t + v) = 2 ^ (a + 1) * v at he
  rw [hm, mul_add, add_mul, one_mul, add_comm (m * v) v] at he
  have hmt : m * t = v := Nat.add_right_cancel he
  have ht : t ∣ v := Dvd.intro_left m hmt
  have ht1 : t = 1 := by
    refine (Nat.sum_properDivisors_dvd ht).resolve_right ?_
    intro htv
    change t = v at htv
    rw [htv] at hmt
    have hlt := Nat.mul_lt_mul_of_pos_right hm1 hv
    rw [one_mul, hmt] at hlt
    exact (lt_irrefl v) hlt
  rw [ht1, mul_one] at hmt
  exact ⟨Nat.sum_properDivisors_eq_one_iff_prime.mp ht1, by rw [hm, hmt]⟩


private lemma triangle108 {a u v : ℕ} (ha : 1 ≤ a) (hu : 1 < u) (hv : v.Prime)
    (he : 2^(a+1) = v+1) (ht : ∃ h : ℕ, 2^a*(u*v) = h*(h+1)/2) : 2^a ≤ (u+2)^2 := by
  obtain ⟨h, ht⟩ := ht
  have hp : 0 < 2^(a+1) := by
    have : 2 ≤ 2^a := Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    omega
  have prod : 2^(a+1) * (u*v) = h*(h+1) := by
    rw [pow_succ, mul_right_comm, ht, Nat.div_mul_cancel (Nat.even_mul_succ_self h).two_dvd]
  -- The full power of two divides whichever consecutive factor is even.
  have hdvd : 2^(a+1) ∣ h*(h+1) := ⟨u*v, prod.symm⟩
  obtain ⟨d, k, huv, hk⟩ : ∃ d k : ℕ, u*v = d*k ∧
      (k = v*d + (d+1) ∨ k+1 = v*d + d) := by
    rcases Nat.even_or_odd h with hh | hh
    · obtain ⟨d, hd⟩ := ((Nat.coprime_two_left.mpr hh.add_one).pow_left (a+1)).dvd_of_dvd_mul_right hdvd
      refine ⟨d, h+1, Nat.eq_of_mul_eq_mul_left hp ?_, Or.inl ?_⟩
      · rw [prod, hd, mul_assoc]
      · rw [hd, he]
        ring
    · obtain ⟨d, hd⟩ := ((Nat.coprime_two_left.mpr hh).pow_left (a+1)).dvd_of_dvd_mul_left hdvd
      refine ⟨d, h, Nat.eq_of_mul_eq_mul_left hp ?_, Or.inr ?_⟩
      · rw [prod, hd]
        ring
      · rw [hd, he]
        ring
  have hd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact Nat.mul_ne_zero (show u ≠ 0 by omega) hv.ne_zero (by rw [huv, hz, zero_mul])
  have hdu : d ≤ u := by
    have hvk : v ≤ k := by
      have := Nat.le_mul_of_pos_right v hd
      omega
    apply Nat.le_of_mul_le_mul_right _ hv.pos
    rw [huv]
    exact Nat.mul_le_mul_left d hvk
  have hvu : v ≤ u+1 := by
    have hvdk : v ∣ d*k := by rw [← huv]; exact dvd_mul_left _ _
    rcases hv.dvd_mul.mp hvdk with hvd | hvk
    · exact (Nat.le_of_dvd hd hvd).trans (by omega)
    -- The difference is d ± 1. It vanishes only in the excluded case u = 1.
    have hpos : 0 < k - v*d := by
      by_contra! hz
      have hd1 : d = 1 := by omega
      rw [hd1, mul_one] at hk hz
      have hkv : k = v := by omega
      have : u = 1 := Nat.eq_of_mul_eq_mul_right hv.pos (by rw [huv, hd1, hkv])
      omega
    have := Nat.le_of_dvd hpos (Nat.dvd_sub hvk (Nat.dvd_mul_right v d))
    omega
  rw [pow_succ] at he
  exact le_trans (by omega : 2^a ≤ u+2) (Nat.le_self_pow (by decide) _)

private lemma even_perfect108 {n : ℕ} (hn : 0<n) (hev : Even n) (he : sigma 1 n=2*n) :
    ∃ j : ℕ, n=j*(j+1)/2 := by
  obtain ⟨a,m,rfl,ha,ho,hm⟩ := setup92 hn hev he
  rw [← pow_succ'] at hm
  obtain ⟨_,ht⟩ := prime_tail92 ha ho.pos hm
  exact ⟨m,by rw [← ht,pow_succ',show m*(2*2^a)=2*(2^a*m) by ring,Nat.mul_div_cancel_left _ (by decide)]⟩

private lemma sig_gt108 {n : ℕ} (hn : 2≤n) : n<sigma 1 n := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hpos : 1 ≤ ∑ i ∈ n.properDivisors,i :=
    single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  omega

private lemma dyadic92 {a m K L : ℕ} (ha : 1≤a) (ho : Odd m) (hk : 3≤K)
    (he : (2^(a+1)-1)*sigma 1 m=K*2^a*m)
    (hs : ∃ j : ℕ, 2^a*m=j*(j+1)/2)
    (hl : ∀ p ∈ m.primeFactors, p ∣ K → sigma 1 (p^m.factorization p) ≤ L) :
    2^a ≤ ((K*m.primeFactors.card+2+L)^(2^(m.primeFactors.card*2))+2)^2 := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (K*m.primeFactors.card+2+L) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  rw [mul_one] at hU
  have hp : 0<U := by omega
  by_cases hsmall : 2^a < U
  · exact hsmall.le.trans (hmax.trans ((Nat.le_add_right _ 2).trans (Nat.le_self_pow (by decide) _)))
  obtain ⟨hy,hyw,hg⟩ := cut92 ho hp
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  have hden := (Nat.mul_le_mul (Nat.le_add_right (K*m.primeFactors.card+2) L)
    (hyw.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))).trans hprod
  have hA : 0<2^a := by positivity
  have hM : 2^(a+1)-1+1=2*2^a := by rw [pow_succ'];omega
  have exactRatio := distance92 ho (by omega : 0<K) hA he hM hy (not_lt.mp hsmall) hden hg
  have hl' : ∀ p ∈ m.primeFactors, p ∣ K → sigma 1 (p^m.factorization p) ≤ U :=
    fun p hq hd => (hl p hq hd).trans (by omega)
  obtain ⟨u,v,hm,hc,heq,huy⟩ := prefix92 ho hl' exactRatio
  have hub := huy.trans ((Nat.le_mul_of_pos_left _ (show 0<K*m.primeFactors.card+2 by omega)).trans
    (hden.trans hmax))
  rw [hm] at ho he hs
  have hu1 : 1 < u := by
    have hu := (ho.of_dvd_nat (dvd_mul_right u v)).pos
    by_contra! hu'
    simp [show u=1 by omega] at heq
    omega
  obtain ⟨hv,hv'⟩ := prime_tail92 ha (ho.of_dvd_nat (dvd_mul_left v u)).pos
    (rest92 ho (by omega : 0<K) hc he heq)
  exact (triangle108 ha hu1 hv hv' hs).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hub _) _)

-- Adapted from @para1lel's odd_sigma_square for oeis-a339599.R1.H2.R1.
private lemma odd_sigma_square108 (k : ℕ) (hk : Odd k) (hs : Odd (sigma 1 k)) : IsSquare k := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨1, by simp⟩
  | prime_pow p n hp hn =>
    have hpo := (Nat.odd_pow_iff hn.ne').mp hk
    rw [sigma_one_apply_prime_pow hp, Finset.odd_sum_iff_odd_card_odd,
      Finset.filter_eq_self.mpr (fun i _ => hpo.pow), Finset.card_range, Nat.odd_iff] at hs
    have he : Even n := Nat.even_iff.mpr (by omega)
    exact he.isSquare_pow p
  | coprime a b _ _ hab ha hb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at hs
    rw [Nat.odd_mul] at hk
    exact (ha hk.1 hs.1).mul (hb hk.2 hs.2)

private lemma pell108 {a m : ℕ} (ho : Odd m) (hs : Odd (sigma 1 m))
    (ht : ∃ h : ℕ, 2^a*m=h*(h+1)/2) :
    ∃ x y : ℕ, m=(x*y)^2 ∧ (2^(a+1)*x^2+1=y^2 ∨ y^2+1=2^(a+1)*x^2) := by
  obtain ⟨s, hsq⟩ := odd_sigma_square108 m ho hs
  rw [← sq] at hsq
  obtain ⟨h, ht⟩ := ht
  have hp : h * (h+1) = 2^(a+1) * m := by
    rw [pow_succ', mul_assoc, ht, Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self h))]
  -- Order the consecutive factors so that v is the odd one.
  obtain ⟨u, v, huv, hv, hp⟩ : ∃ u v : ℕ, (u+1=v ∨ v+1=u) ∧ Odd v ∧ u*v = 2^(a+1)*m := by
    by_cases hh : Odd h
    · exact ⟨h+1, h, Or.inr rfl, hh, (mul_comm _ _).trans hp⟩
    · rw [Nat.odd_iff] at hh
      exact ⟨h, h+1, Or.inl rfl, Nat.odd_iff.mpr (by omega), hp⟩
  have hc : u.Coprime v := by rcases huv with rfl | rfl <;> simp
  have hd : 2^(a+1) ∣ u :=
    ((Nat.coprime_two_left.mpr hv).pow_left (a+1)).dvd_of_dvd_mul_right ⟨m, hp⟩
  obtain ⟨t, hu⟩ := hd
  have htv : t.Coprime v := hc.of_dvd_left (hu.symm ▸ dvd_mul_left t (2^(a+1)))
  rw [hu, mul_assoc] at hp
  have hm := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^(a+1)) hp
  have hprod := hm.trans hsq
  have hg : IsUnit (gcd t v) := Nat.isUnit_iff.mpr htv.gcd_eq_one
  have hg' : IsUnit (gcd v t) := Nat.isUnit_iff.mpr htv.symm.gcd_eq_one
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow hg hprod
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow hg' ((mul_comm _ _).trans hprod)
  exact ⟨x, y, by rw [← hm, hx, hy, mul_pow], by rwa [hu, hx, hy] at huv⟩

private lemma pell108_not_odd {a m : ℕ} (ho : Odd m) (hs : Odd (sigma 1 m))
    (ht : ∃ h : ℕ, 2^a*m=h*(h+1)/2) : ¬ Odd a := by
  obtain ⟨x, y, hm, he⟩ := pell108 ho hs ht
  rw [hm, Nat.odd_pow_iff (by decide : 2 ≠ 0), Nat.odd_mul] at ho
  rintro ⟨b, hb⟩
  have ha : a+1 = (b+1)*2 := by omega
  rw [ha, pow_mul, ← mul_pow] at he
  have gap (s t : ℕ) (p : 0 < s) (eq : s^2 + 1 = t^2) : False := by
    rcases le_or_gt t s with h | h
    · have := Nat.pow_le_pow_left h 2
      omega
    · nlinarith only [p, eq, Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 2]
  exact he.elim (gap _ _ (Nat.mul_pos (by positivity) ho.1.pos)) (gap _ _ ho.2.pos)

private lemma special108 {n : ℕ} (h : n = 120 ∨ n = 523776) :
    (∃ j : ℕ, n = j * (j + 1) / 2) ∧ sigma 1 n = 3 * n := by
  rcases h with rfl | rfl
  · refine ⟨⟨15, rfl⟩, ?_⟩
    rw [show (120 : ℕ) = 2 ^ 3 * 3 ^ 1 * 5 ^ 1 by decide,
      isMultiplicative_sigma.map_mul_of_coprime,
      isMultiplicative_sigma.map_mul_of_coprime,
      sigma_apply_prime_pow Nat.prime_two, sigma_apply_prime_pow Nat.prime_three,
      sigma_apply_prime_pow (by decide : Nat.Prime 5)]
    · norm_num [sum_range_succ]
    all_goals decide
  · refine ⟨⟨1023, rfl⟩, ?_⟩
    rw [show (523776 : ℕ) = 2 ^ 9 * 3 ^ 1 * 11 ^ 1 * 31 ^ 1 by decide,
      isMultiplicative_sigma.map_mul_of_coprime,
      isMultiplicative_sigma.map_mul_of_coprime,
      isMultiplicative_sigma.map_mul_of_coprime,
      sigma_apply_prime_pow Nat.prime_two, sigma_apply_prime_pow Nat.prime_three,
      sigma_apply_prime_pow (by decide : Nat.Prime 11),
      sigma_apply_prime_pow (by decide : Nat.Prime 31)]
    · norm_num [sum_range_succ]
    all_goals decide

private lemma root108 {n h : ℕ} (he : n = h * (h + 1) / 2) :
    Nat.sqrt (8 * n + 1) = 2 * h + 1 ∧ (Nat.sqrt (8 * n + 1)) ^ 2 = 8 * n + 1 := by
  have hn : 2 * n = h * (h + 1) := by
    rw [he, Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one h)]
  have hs : 8 * n + 1 = (2 * h + 1) ^ 2 := by
    calc
      8 * n + 1 = 4 * (2 * n) + 1 := by ring
      _ = (2 * h + 1) ^ 2 := by rw [hn]; ring
  rw [hs, Nat.sqrt_eq']
  exact ⟨rfl, rfl⟩

private lemma height108 {a m K L : ℕ} (ha : 1≤a) (ho : Odd m) (hk : 3≤K)
    (he : (2^(a+1)-1)*sigma 1 m=K*2^a*m) (hs : ∃ j : ℕ, 2^a*m=j*(j+1)/2)
    (hl : ∀ p ∈ m.primeFactors, p ∣ K → sigma 1 (p^m.factorization p) ≤ L) :
    let J := m.primeFactors.card
    let B := ((K*J+2+L)^(2^(J*2))+2)^2
    2^a ≤ B ∧ m ∈ Icc 1 ((K*B*J+1)^(2^(J*2))) := by
  intro J B
  have hp : 0<2^a := by positivity
  have hm : Odd (2^(a+1)-1) := ⟨2^a-1,by rw [pow_succ'];omega⟩
  have hd := dyadic92 ha ho hk he hs hl
  refine ⟨hd,mem_Icc.mpr ⟨ho.pos,?_⟩⟩
  have hle : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self m ho.pos.ne')
  exact hle.trans ((fixed92 ho hp (by omega : 0<K) hm he).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right J (Nat.mul_le_mul_left K hd)) 1) _))

/-- Odd entries, with a finite interval at each support size. -/
def H1 : Prop :=
  ∀ J : ℕ, ∀ K ∈ Icc 2 (J+2), ∀ m ∈ Icc 2 ((K*J+1)^(2^(J*2))),
    Odd m → m.primeFactors.card=J → (Nat.sqrt (8*m+1))^2=8*m+1 →
    (Odd K → ∃ x y : ℕ, m=(x*y)^2 ∧ (2*x^2+1=y^2 ∨ y^2+1=2*x^2)) →
    sigma 1 m ≠ K*m

/-- Nontrivial dyadic part, no odd prime shared with the multiplier. -/
def H2 : Prop :=
  ∀ J : ℕ, ∀ K ∈ Icc 3 (J+2),
    let B := ((K*J+2)^(2^(J*2))+2)^2
    ∀ m ∈ Icc 1 ((K*B*J+1)^(2^(J*2))), Odd m → m.primeFactors.card=J →
    (∀ p ∈ m.primeFactors, ¬p ∣ K) →
    let D := 2*sigma 1 m-K*m
    let A := sigma 1 m/D
    0<D → D*A=sigma 1 m → A≤B → (∃ a : ℕ, 1≤a ∧ A=2^a) →
    (Nat.sqrt (8*(A*m)+1))^2=8*(A*m)+1 →
    (Odd (sigma 1 m) → ∃ b x y : ℕ, A=4^b ∧ m=(x*y)^2 ∧
      (2*A*x^2+1=y^2 ∨ y^2+1=2*A*x^2)) → A*m=120 ∨ A*m=523776

/-- A shared prime block of maximal divisor sum fixes the extra parameter. -/
def H3 : Prop :=
  ∀ J : ℕ, ∀ K ∈ Icc 3 (J+2), ∀ p ∈ K.primeFactors, ∀ e : ℕ, 1≤e →
    let L := sigma 1 (p^e)
    let B := ((K*J+2+L)^(2^(J*2))+2)^2
    ∀ m ∈ Icc 1 ((K*B*J+1)^(2^(J*2))), Odd m → m.primeFactors.card=J →
    m.factorization p=e → (∀ q ∈ m.primeFactors, q ∣ K → sigma 1 (q^m.factorization q) ≤ L) →
    let D := 2*sigma 1 m-K*m
    let A := sigma 1 m/D
    0<D → D*A=sigma 1 m → A≤B → (∃ a : ℕ, 1≤a ∧ A=2^a) →
    (Nat.sqrt (8*(A*m)+1))^2=8*(A*m)+1 →
    (Odd (sigma 1 m) → ∃ b x y : ℕ, A=4^b ∧ m=(x*y)^2 ∧
      (2*A*x^2+1=y^2 ∨ y^2+1=2*A*x^2)) → A*m=120 ∨ A*m=523776

theorem main : H1 → H2 → H3 → OMA.R_oeis_a330532_R1.H2 := by
  have odd108 (h1 : H1) {m K : ℕ} (hm : 2 ≤ m) (ho : Odd m) (hk : 2≤K)
      (he : sigma 1 m=K*m) (ht : ∃ h : ℕ, m=h*(h+1)/2) : False := by
    have he' : 1*sigma 1 m=K*1*m := by simpa using he
    have hK := multiplier92 ho Nat.one_pos (by decide : 1<2*1) he'
    have hb := fixed92 ho Nat.one_pos (by omega : 0<K) (by decide : Odd 1) he'
    rw [mul_one] at hb
    obtain ⟨h,hh⟩ := ht
    refine h1 _ _ (mem_Icc.mpr ⟨hk,hK⟩) _ (mem_Icc.mpr ⟨hm,(sig_gt108 hm).le.trans hb⟩)
      ho rfl (root108 hh).2 ?_ he
    intro hko
    have hs : Odd (sigma 1 m) := he.symm ▸ hko.mul ho
    simpa only [zero_add,pow_one] using pell108 (a:=0) ho hs ⟨h,by simpa using hh⟩

  have even108 (h2 : H2) (h3 : H3) {a m K : ℕ} (ha : 1≤a) (ho : Odd m) (hk : 3≤K)
      (he : (2^(a+1)-1)*sigma 1 m=K*2^a*m) (ht : ∃ j : ℕ, 2^a*m=j*(j+1)/2) :
      2^a*m=120 ∨ 2^a*m=523776 := by
    have hp : 0<2^a := by positivity
    have hK := mem_Icc.mpr ⟨hk,multiplier92 ho hp (by rw [pow_succ'];omega : 2^(a+1)-1<2*2^a) he⟩
    obtain ⟨hd,hw,hq⟩ := recover92 ho he
    have hs := (root108 (Classical.choose_spec ht)).2
    have hP : Odd (sigma 1 m) → ∃ b x y : ℕ, 2^a=4^b ∧ m=(x*y)^2 ∧
        (2*2^a*x^2+1=y^2 ∨ y^2+1=2*2^a*x^2) := by
      intro hodd
      obtain ⟨b,hb⟩ := Nat.not_odd_iff_even.mp (pell108_not_odd ho hodd ht)
      obtain ⟨x,y,hxy,heq⟩ := pell108 ho hodd ht
      rw [pow_succ'] at heq
      exact ⟨b,x,y,by rw [hb,← two_mul,pow_mul];rfl,hxy,heq⟩
    let S := m.primeFactors.filter (· ∣ K)
    by_cases hn : S.Nonempty
    · obtain ⟨p,hpS,hmax⟩ := exists_max_image S (fun q => sigma 1 (q^m.factorization q)) hn
      obtain ⟨hpm,hpk⟩ := mem_filter.mp hpS
      have hpm' := Nat.mem_primeFactors.mp hpm
      have hpk' := Nat.mem_primeFactors.mpr ⟨hpm'.1,hpk,by omega⟩
      have hl : ∀ q ∈ m.primeFactors, q ∣ K → sigma 1 (q^m.factorization q) ≤ sigma 1 (p^m.factorization p) :=
        fun q hq hdq => hmax q (mem_filter.mpr ⟨hq,hdq⟩)
      have he1 : 1 ≤ m.factorization p := (hpm'.1.pow_dvd_iff_le_factorization ho.pos.ne').mp
        (by rw [pow_one];exact hpm'.2.1)
      obtain ⟨hdB,hmB⟩ := height108 ha ho hk he ht hl
      specialize h3 _ _ hK p hpk' _ he1 m hmB ho rfl rfl hl
      dsimp only at h3
      rw [hw] at h3
      exact h3 hd hq hdB ⟨a,ha,rfl⟩ hs hP
    · have hnone : ∀ p ∈ m.primeFactors, ¬p ∣ K := fun p hp' hd' => hn ⟨p,mem_filter.mpr ⟨hp',hd'⟩⟩
      obtain ⟨hdB,hmB⟩ := height108 (L:=0) ha ho hk he ht (fun p hq hdq => (hnone p hq hdq).elim)
      specialize h2 _ _ hK m hmB ho rfl hnone
      dsimp only at h2
      rw [hw] at h2
      exact h2 hd hq hdB ⟨a,ha,rfl⟩ hs hP
  intro h1 h2 h3 n hn
  have hp : 0<n := by omega
  have heq : OMA.S_oeis_a330532.sigma n=sigma 1 n := (sigma_one_apply n).symm
  unfold OMA.S_oeis_a330532.Multiperfect
  rw [heq]
  constructor
  · rintro ⟨ht,_,K,hK⟩
    rw [mul_comm n] at hK
    have hk : 2≤K := by
      by_contra! hl
      have hle := Nat.mul_le_mul_right n (show K≤1 by omega)
      rw [one_mul,← hK] at hle
      exact (sig_gt108 hn).not_ge hle
    rcases Nat.even_or_odd n with hev | ho
    · by_cases he : K=2
      · exact Or.inl ⟨hev,by rw [hK,he]⟩
      obtain ⟨a,m,rfl,ha,ho,hm⟩ := setup92 hp hev hK
      exact Or.inr (even108 h2 h3 ha ho (by omega) hm ht)
    · exact (odd108 h1 hn ho hk hK ht).elim
  · rintro (⟨hev,he⟩|hs)
    · exact ⟨even_perfect108 hp hev he,hp,he.symm ▸ dvd_mul_left n 2⟩
    · obtain ⟨ht,he⟩ := special108 hs
      exact ⟨ht,hp,he.symm ▸ dvd_mul_left n 3⟩

end OMA.R_oeis_a330532_R1_H2_R1
