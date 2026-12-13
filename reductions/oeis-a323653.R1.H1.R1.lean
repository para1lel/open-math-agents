import OMAReductions.R_oeis_a323653_R1

/-!
# Deficient valuations of prime-power abundancies

For the question of Antti Karttunen, stated by Sudharsan Rajendiran and
reduced by @baenregod (#125650). @mrcoven94 (note 1686947) identified
the obstruction at multiplier four. The height bounds and iteration
adapt @para1lel #277032, #277072 and #277284.

Suppose n=2^a h t has multiplier p^j with v_p(n)<j. Here h retains the
repeated odd primes, k=ω(h), and t consists of the simple odd primes.

* For p=2, necessarily a<j≤k+3. From h and a alone, pad the denominator
  with extra powers of two to reconstruct t in 2k+6 gcd iterations.
  A quotient and a logarithm then give j. Six odd primes are necessary,
  and twenty-one if n is odd or j≥3.
* For odd p, the only possible shared prime has local sum at most p^j.
  This gives an adaptive cutoff for 2^a by the limiting-product argument.
  At most a simple odd primes occur, determined by a,h,p,j. There must be
  at least 58 odd primes, 291 if 3 is absent, and 2897 if p^j≥25.

The two residual exclusions are unbounded. At each fixed number of odd
prime factors the stated inequalities give finite searches.
-/

namespace OMA.R_oeis_a323653_R1_H1_R1
open Finset ArithmeticFunction

/- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
private lemma mc_mul_error {x y a b e f : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-a| ≤ e) (hb : |y-b| ≤ f) :
    |x*y-a*b| ≤ e+f := by
  calc
    |x*y-a*b| ≤ |x*y-a*y| + |a*y-a*b| := abs_sub_le _ _ _
    _ = |x-a| * y + a * |y-b| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg ha]
    _ ≤ e+f := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans hx)
      ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hb)


/- Odd approximate numerator means that no limiting factor (p−1)/p was
used. The only remaining errors then all have the same sign. -/
set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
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
set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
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
set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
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


set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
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


-- Adapted from @para1lel #276023, with the approximating factors specified explicitly.
set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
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

set_option maxHeartbeats 850000 in
private lemma shared94 {p j m q : ℕ} (hp : p.Prime) (hm : m.factorization p < j)
    (hq : q ∈ m.primeFactors) (hd : q ∣ p^j) : sigma 1 (q^m.factorization q) ≤ p^j := by
  have hq' := Nat.prime_of_mem_primeFactors hq
  have he := (hp.dvd_iff_eq hq'.ne_one).mp (hq'.dvd_of_dvd_pow hd)
  subst q
  rw [sigma_one_apply_prime_pow hp]
  have hg := geom_sum_mul_add (p-1) (m.factorization p+1)
  rw [Nat.sub_add_cancel hp.one_le] at hg
  refine le_trans ?_ (Nat.pow_le_pow_right hp.pos hm)
  have hi := Nat.le_mul_of_pos_right (∑ i ∈ range (m.factorization p+1),p^i)
    (Nat.sub_pos_of_lt hp.one_lt)
  exact hi.trans ((Nat.le_succ _).trans (le_of_eq hg))

set_option maxHeartbeats 850000 in
private lemma exp94 {n m p a j : ℕ} (hn : 0 < n) (he : n=2^a*m)
    (hp : p.Prime) (ho : Odd m) (hl : n.factorization p < j) :
    (p=2 → a<j) ∧ m.factorization p < j := by
  constructor
  · rintro rfl
    exact lt_of_le_of_lt ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp ⟨m,he⟩) hl
  · have hd : p^m.factorization p ∣ m := (hp.pow_dvd_iff_le_factorization ho.pos.ne').mpr le_rfl
    exact lt_of_le_of_lt ((hp.pow_dvd_iff_le_factorization hn.ne').mp
      (hd.trans (by rw [he];exact dvd_mul_left m _))) hl

set_option maxHeartbeats 850000 in
private lemma dyadic94 {a m p j : ℕ} (ho : Odd m) (hp0 : p.Prime) (hm0 : m.factorization p < j)
    (he : (2^(a+1)-1)*sigma 1 m=p^j*2^a*m)
    (hop : Odd p) :
    2^a ≤ (p^j*m.primeFactors.card+2+p^j)^(2^(m.primeFactors.card*2)) := by
  let K := p^j
  have hodd : Odd K := hop.pow
  have hk : 0<K := pow_pos hp0.pos j
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (p^j*m.primeFactors.card+2+p^j) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  rw [mul_one] at hU
  have hp : 0<U := by omega
  by_cases hsmall : 2^a < U
  · exact hsmall.le.trans hmax
  obtain ⟨hy,hyw,hg⟩ := cut92 ho hp
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  have hden := (Nat.mul_le_mul (Nat.le_add_right (K*m.primeFactors.card+2) K)
    (hyw.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))).trans hprod
  have hA : 0<2^a := by positivity
  have hM : 2^(a+1)-1+1=2*2^a := by rw [pow_succ'];omega
  have exactRatio := distance92 ho hk hA he hM hy (not_lt.mp hsmall) hden hg
  have hl' : ∀ p ∈ m.primeFactors, p ∣ K → sigma 1 (p^m.factorization p) ≤ U :=
    fun q hq hd => (shared94 hp0 hm0 hq hd).trans (le_trans (Nat.le_add_left _ _) hU)
  obtain ⟨u,v,hm,_,heq,_⟩ := prefix92 ho hl' exactRatio
  have hodd' := hodd.mul (ho.of_dvd_nat (show u ∣ m from ⟨v,hm⟩))
  rw [← heq] at hodd'
  rw [Nat.odd_iff] at hodd'
  omega

-- Adapted from @para1lel #276664 (shape87), extracting primes of exponent one.
set_option maxHeartbeats 850000 in
private lemma split91 {n : ℕ} (hn : 0 < n) :
    ∃ h t : ℕ, n = h*t ∧ 0 < h ∧ Squarefree t ∧ h.Coprime t ∧
      (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) ∧
      n.primeFactors.card = h.primeFactors.card + t.primeFactors.card := by
  let S := n.primeFactors.filter fun p => n.factorization p = 1
  let t := ∏ p ∈ S, p
  have hp (p) (u : p ∈ S) := Nat.prime_of_mem_primeFactors (mem_filter.mp u).1
  have hs : t.primeFactors = S := Nat.primeFactors_prod hp
  have hd : t ∣ n := (prod_dvd_prod_of_subset S n.primeFactors (fun p => p)
    (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  obtain ⟨h, he⟩ := hd
  have hy : n = h*t := he.trans (mul_comm _ _)
  have hh := Nat.pos_of_dvd_of_pos (show h ∣ n from ⟨t, hy⟩) hn
  have ht := Nat.pos_of_dvd_of_pos (show t ∣ n from ⟨h, he⟩) hn
  have hf (p) (ph : p ∈ h.primeFactors) : p ∉ t.primeFactors ∧ 2 ≤ h.factorization p := by
    have pn := Nat.primeFactors_mono (show h ∣ n from ⟨t, hy⟩) hn.ne' ph
    have pt : t.factorization p ≠ 0 ↔ n.factorization p = 1 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization, hs, mem_filter, and_iff_right pn]
    have pf : h.factorization p ≠ 0 := Finsupp.mem_support_iff.mp ph
    have pe : n.factorization p = h.factorization p + t.factorization p := by
      rw [hy, Nat.factorization_mul hh.ne' ht.ne', Finsupp.add_apply]
    rw [← Nat.support_factorization t, Finsupp.mem_support_iff]
    omega
  have hc := (Nat.disjoint_primeFactors hh.ne' ht.ne').mp
    (disjoint_left.mpr fun {p} u => (hf p u).1)
  refine ⟨h, t, hy, hh, ?_, hc, fun p u => (hf p u).2, ?_⟩
  · exact squarefree_prod_of_pairwise_isCoprime (fun p u q v hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p u) (hp q v)).mpr hne))
      (fun p u => (hp p u).squarefree)
  · rw [hy, hc.primeFactors_mul, card_union_of_disjoint hc.disjoint_primeFactors]

set_option maxHeartbeats 850000 in
private lemma prime_sigma {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simp [sigma_one_apply,hp.divisors,hp.ne_one.symm,add_comm]

set_option maxHeartbeats 850000 in
private lemma sqfree_products {t : ℕ} (hs : Squarefree t) :
    sigma 1 t = ∏ r ∈ t.primeFactors, (r+1) := by
  have e := Nat.prod_primeFactors_of_squarefree hs
  conv_lhs => rw [← e]
  rw [isMultiplicative_sigma.map_prod]
  · exact Finset.prod_congr rfl (fun r hr => prime_sigma (Nat.prime_of_mem_primeFactors hr))
  · intro r hr s hs' hn
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hr) (Nat.prime_of_mem_primeFactors hs')).mpr hn

set_option maxHeartbeats 850000 in
private lemma odd_budget {t : ℕ} (hs : Squarefree t) (ho : Odd t) :
    2^t.primeFactors.card ∣ sigma 1 t := by
  rw [sqfree_products hs, ← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr => ?_
  have h := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
  rw [Nat.odd_iff] at h
  omega

set_option maxHeartbeats 850000 in
private lemma odd_terminal {s : ℕ} (hs : Squarefree s) (ho : Odd s) (hd : s ∣ sigma 1 s) : s = 1 := by
  by_contra hn
  obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd hn
  have hne : s.primeFactors.Nonempty := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hdp,hs.ne_zero⟩⟩
  have hle := Nat.le_of_dvd (sigma_pos_iff.mpr (Nat.pos_of_ne_zero hs.ne_zero))
    (((Nat.coprime_two_left.mpr ho).pow_left _).mul_dvd_of_dvd_of_dvd (odd_budget hs ho) hd)
  apply (not_lt_of_ge hle)
  rw [sqfree_products hs]
  calc
    _ < ∏ r ∈ s.primeFactors, (2*r) := Finset.prod_lt_prod_of_nonempty
      (fun _ _ => Nat.succ_pos _) (fun r hr => by have := (Nat.prime_of_mem_primeFactors hr).two_le; omega) hne
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.prod_primeFactors_of_squarefree hs]

set_option maxHeartbeats 850000 in
private lemma strip_divides {x N y : ℕ} (hn : 0 < N) :
    x / Nat.gcd x N ∣ y ↔ x ∣ N*y := by
  let g := Nat.gcd x N
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x hn
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dn : g ∣ N := Nat.gcd_dvd_right _ _
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h : x ∣ N*y ↔ x/g ∣ N/g*y := by
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hg, ← mul_assoc, Nat.mul_div_cancel' dx, Nat.mul_div_cancel' dn]
  exact h.trans (Iff.intro hc.dvd_of_dvd_mul_left (fun d => dvd_mul_of_dvd_right d _)) |>.symm

/- From a divisor x of the tail, the reduced numerator of C σ(x)/N
produces another divisor. Iteration from one recovers the entire tail. -/
set_option maxHeartbeats 850000 in
private lemma tail_iteration {t C N a l : ℕ} (hs : Squarefree t) (ho : Odd t)
    (hn : 0 < N) (h : C*sigma 1 t*2^l = N*t) (hk : t.primeFactors.card ≤ a) :
    (fun x : ℕ => (C*sigma 1 x) / Nat.gcd (C*sigma 1 x) N)^[a] 1 = t := by
  let f := fun x : ℕ => (C*sigma 1 x) / Nat.gcd (C*sigma 1 x) N
  have hft : f t = t := by
    apply Nat.dvd_antisymm
    · apply (strip_divides hn).mpr
      rw [← h]
      exact dvd_mul_right _ _
    apply ((Nat.coprime_two_right.mpr ho).pow_right l).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left hn
    rw [← h,← mul_assoc N (f t)]
    exact mul_dvd_mul ((strip_divides hn).mp (dvd_refl (f t))) (dvd_refl _)
  have hmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : f x ∣ f y := by
    have sy := hs.squarefree_of_dvd dy
    obtain ⟨z,rfl⟩ := d
    have hh : C*sigma 1 x ∣ C*sigma 1 (x*z) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul sy)]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
    exact (strip_divides hn).mpr (hh.trans ((strip_divides hn).mp (dvd_refl _)))
  have fixed (x : ℕ) (dx : x ∣ t) (e : f x = x) : x = t := by
    obtain ⟨s,he⟩ := dx
    have hsf : Squarefree (x*s) := he ▸ hs
    have hd : C*sigma 1 x ∣ N*x := (strip_divides hn).mp (dvd_of_eq e)
    have xpos := Nat.pos_of_ne_zero hsf.of_mul_left.ne_zero
    have hmul : N*x*s = C*sigma 1 x*(sigma 1 s*2^l) := by
      rw [he, isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hsf)] at h
      rw [mul_assoc, ← h]; ring
    have hdiv : s ∣ sigma 1 s := by
      have hcx := Nat.pos_of_ne_zero (show C*sigma 1 x ≠ 0 from left_ne_zero_of_mul
        (show C*sigma 1 x*(sigma 1 s*2^l) ≠ 0 by rw [← hmul]; exact mul_ne_zero (mul_ne_zero hn.ne' xpos.ne') hsf.of_mul_right.ne_zero))
      have hos := ho.of_dvd_nat (show s ∣ t by rw [he];exact dvd_mul_left _ _)
      apply ((Nat.coprime_two_right.mpr hos).pow_right l).dvd_of_dvd_mul_right
      apply Nat.dvd_of_mul_dvd_mul_left hcx
      rw [← hmul]
      exact Nat.mul_dvd_mul hd (dvd_refl _)
    rw [he, odd_terminal hsf.of_mul_right (ho.of_dvd_nat (by rw [he];exact dvd_mul_left _ _)) hdiv, mul_one]
  have iter (n : ℕ) : f^[n] 1 ∣ t ∧ f^[n] 1 ∣ f (f^[n] 1) ∧
      (f^[n] 1 = t ∨ n ≤ (f^[n] 1).primeFactors.card) := by
    induction n with
    | zero => exact ⟨one_dvd _, one_dvd _, Or.inr (Nat.zero_le _)⟩
    | succ n ih =>
      obtain ⟨dx,df,ih⟩ := ih
      let x := f^[n] 1
      have dt : f x ∣ t := (hmono x t dx (dvd_refl t)).trans (dvd_of_eq hft)
      rw [Function.iterate_succ_apply']
      refine ⟨dt,hmono x (f x) df dt,?_⟩
      rcases ih with he|he
      · exact Or.inl (by rw [he,hft])
      by_cases eq : f x = x
      · exact Or.inl (eq.trans (fixed x dx eq))
      right
      have sy := hs.squarefree_of_dvd dt
      have sx := hs.squarefree_of_dvd dx
      apply lt_of_le_of_lt he
      apply Finset.card_lt_card
      refine ⟨Nat.primeFactors_mono df sy.ne_zero,fun hsub => eq ?_⟩
      exact (Nat.prod_primeFactors_of_squarefree sy).symm.trans
        ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) (Finset.Subset.antisymm hsub
          (Nat.primeFactors_mono df sy.ne_zero))).trans (Nat.prod_primeFactors_of_squarefree sx))
  obtain ⟨dx,df,he⟩ := iter a
  rcases he with he|he
  · exact he
  have hx := hs.squarefree_of_dvd dx
  have eq := Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono dx hs.ne_zero) (hk.trans he)
  exact (Nat.prod_primeFactors_of_squarefree hx).symm.trans
    ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) eq).trans (Nat.prod_primeFactors_of_squarefree hs))

set_option maxHeartbeats 850000 in
private lemma split94 {a h t P : ℕ} (ho : Odd (h*t)) (hc : h.Coprime t) (hs : Squarefree t)
    (he : (2^(a+1)-1)*sigma 1 (h*t)=P*2^a*(h*t)) :
    P ≤ h.primeFactors.card+t.primeFactors.card+2 ∧
    2^t.primeFactors.card ∣ P*2^a ∧
    (2^(a+1)-1)*sigma 1 h*sigma 1 t = P*2^a*h*t := by
  have hM : 2^(a+1)-1 < 2*2^a := by rw [pow_succ'];exact Nat.sub_lt (by positivity) Nat.one_pos
  have hmul := multiplier92 ho (show 0<2^a by positivity) hM he
  rw [hc.primeFactors_mul,card_union_of_disjoint hc.disjoint_primeFactors] at hmul
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,← mul_assoc,← mul_assoc (P*2^a)] at he
  refine ⟨hmul,?_,he⟩
  apply ((Nat.coprime_two_left.mpr ho).pow_left _).dvd_of_dvd_mul_right
  rw [← mul_assoc (P*2^a),← he]
  exact dvd_mul_of_dvd_right (odd_budget hs (ho.of_dvd_nat (dvd_mul_left t h))) _

set_option maxHeartbeats 850000 in
private lemma two_recover94 {a h t j : ℕ} (ho : Odd (h*t)) (hc : h.Coprime t) (hs : Squarefree t)
    (ha : a<j) (he : (2^(a+1)-1)*sigma 1 (h*t)=2^j*2^a*(h*t)) :
    let k := h.primeFactors.card
    let C := (2^(a+1)-1)*sigma 1 h
    let l := 2*k+6
    j ≤ k+3 ∧ t.primeFactors.card ≤ l ∧
    (fun x : ℕ => C*sigma 1 x / Nat.gcd (C*sigma 1 x) (2^l*h))^[l] 1 = t ∧
    Nat.log 2 (C*sigma 1 t / (2^a*(h*t))) = j := by
  intro k C l
  obtain ⟨hu,hd,hc'⟩ := split94 ho hc hs he
  rw [← pow_add] at hd
  have ht := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp hd
  have hj : j ≤ k+3 := by
    have hpow (n : ℕ) (hn : 4≤n) : 3*n ≤ 2^n := by
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ n hn ih => rw [pow_succ];omega
    change 2^j ≤ k+_+2 at hu
    by_cases hj4 : 4≤j
    · have := hpow j hj4;omega
    · omega
  have hl : j+a≤l := by unfold l; omega
  have hh := (ho.of_dvd_nat (dvd_mul_right h t)).pos
  refine ⟨hj,ht.trans hl,?_,?_⟩
  · apply tail_iteration hs (ho.of_dvd_nat (dvd_mul_left t h)) (by positivity) (l := l-(j+a)) _ (ht.trans hl)
    change C*sigma 1 t= _ at hc'
    rw [hc',← pow_add,show 2^(j+a)*h*t*2^(l-(j+a))=2^(j+a)*2^(l-(j+a))*h*t by ring,
      ← pow_add,Nat.add_sub_of_le hl]
  · have hpos := ho.pos
    have hquot : C*sigma 1 t = 2^j*(2^a*(h*t)) := hc'.trans (by ring)
    rw [hquot,Nat.mul_div_cancel _ (by positivity),Nat.log_pow (by decide : 1<2)]

set_option maxHeartbeats 850000 in
private lemma odd_recover94 {a h t p j : ℕ} (ho : Odd (h*t)) (hc : h.Coprime t) (hs : Squarefree t)
    (hp : p.Prime) (hop : Odd p) (he : (2^(a+1)-1)*sigma 1 (h*t)=p^j*2^a*(h*t)) :
    let C := (2^(a+1)-1)*sigma 1 h
    t.primeFactors.card ≤ a ∧ p^j ≤ h.primeFactors.card+a+2 ∧
    (fun x : ℕ => C*sigma 1 x / Nat.gcd (C*sigma 1 x) (p^j*2^a*h))^[a] 1 = t := by
  intro C
  obtain ⟨hu,hd,hc'⟩ := split94 ho hc hs he
  have cop := Nat.coprime_two_left.mpr (show Odd (p^j) from hop.pow)
  have ht := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp ((cop.pow_left _).dvd_of_dvd_mul_left hd)
  have hh := (ho.of_dvd_nat (dvd_mul_right h t)).pos
  have hpp := hp.pos
  refine ⟨ht,by omega,tail_iteration (l:=0) hs (ho.of_dvd_nat (dvd_mul_left t h)) (by positivity) ?_ ht⟩
  simpa only [pow_zero,mul_one] using hc'

-- Adapted from @para1lel's finite Euler-product comparison in a84/Sieve.lean.
-- Among sets of at most k odd primes the first k maximize the product p/(p-1).
set_option maxHeartbeats 850000 in
private lemma count94 {m u v : ℕ} (D k : ℕ) (ho : Odd m)
    (hab : u*m ≤ v*sigma 1 m) (hD : 1 < D)
    (hc : let l := (List.range D).filter fun p => decide (3 ≤ p ∧ Nat.Prime p)
          k ≤ l.length ∧ v*l.prod < u*(l.map (fun p => p-1)).prod) :
    k < m.primeFactors.card := by
  by_contra! hk
  let t := m.primeFactors
  let l := (List.range D).filter fun p => decide (3 ≤ p ∧ Nat.Prime p)
  let s := l.toFinset
  have hn : l.Nodup := List.nodup_range.filter _
  have hs (p : ℕ) (hp : p ∈ s) : 1 < p ∧ p ≤ D := by
    obtain ⟨hr,hp'⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    exact ⟨lt_of_lt_of_le (by decide : 1 < 3) (of_decide_eq_true hp').1,
      (List.mem_range.mp hr).le⟩
  have ht (p : ℕ) (hp : p ∈ t) (hps : p ∉ s) : D ≤ p := by
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hd)
    by_contra! hlt
    apply hps
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hlt,
      decide_eq_true ⟨by have := hpr.two_le; omega, hpr⟩⟩)
  have hdiff : (t \ s).card ≤ (s \ t).card := by
    have hcard : t.card ≤ s.card := by
      rw [show s = l.toFinset from rfl, List.toFinset_card_of_nodup hn]
      exact hk.trans hc.1
    have h₁ := card_sdiff_add_card_inter t s
    have h₂ := card_sdiff_add_card_inter s t
    rw [inter_comm] at h₂
    omega
  let w := fun p : ℕ => (p : ℚ) / (p-1 : ℕ)
  have mono {x y : ℕ} (hx : 1 < x) (hxy : x ≤ y) : w y ≤ w x := by
    unfold w
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt (hx.trans_le hxy))
      (by exact_mod_cast Nat.sub_pos_of_lt hx), Nat.cast_sub hx.le,
      Nat.cast_sub (hx.le.trans hxy), Nat.cast_one]
    linarith only [show (x:ℚ) ≤ y by exact_mod_cast hxy]
  have hw : 1 ≤ w D := by
    unfold w
    rw [one_le_div (by exact_mod_cast Nat.sub_pos_of_lt hD)]
    exact_mod_cast Nat.sub_le D 1
  have hnn (p : ℕ) : 0 ≤ w p := by unfold w; positivity
  have hprod : (∏ p ∈ t, w p) ≤ ∏ p ∈ s, w p := by
    rw [← prod_inter_mul_prod_sdiff t s, ← prod_inter_mul_prod_sdiff s t, inter_comm s t]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p _ => hnn p)
    calc
      _ ≤ ∏ _p ∈ t \ s, w D := prod_le_prod (fun p _ => hnn p) fun p hp =>
        mono hD (ht p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
      _ ≤ ∏ _p ∈ s \ t, w D := by
        simpa only [prod_const] using pow_le_pow_right₀ hw hdiff
      _ ≤ _ := prod_le_prod (fun _ _ => hnn _) fun p hp =>
        (hs p (mem_sdiff.mp hp).1).elim fun h k => mono h k
  have ht0 : 0 < ∏ p ∈ t, (p-1) := prod_pos fun p hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hs0 : 0 < ∏ p ∈ s, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hs p hp).1
  have hbig : (u:ℚ) ≤ v * (∏ p ∈ t, w p) := by
    unfold w
    rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← mul_div_assoc,
      le_div_iff₀ (by exact_mod_cast ht0)]
    have he : u*(∏ p ∈ t, (p-1)) ≤ v*(∏ p ∈ t, p) := by
      apply Nat.le_of_mul_le_mul_left _ ho.pos
      rw [← mul_assoc, mul_comm m u, mul_left_comm m v]
      refine (Nat.mul_le_mul_right _ hab).trans ?_
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (euler91 ho.pos)
    exact_mod_cast he
  have hsmall : (v:ℚ) * (∏ p ∈ s, w p) < u := by
    unfold w
    rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← mul_div_assoc,
      div_lt_iff₀ (by exact_mod_cast hs0), show s = l.toFinset from rfl,
      List.prod_toFinset _ hn, List.prod_toFinset _ hn, List.map_id']
    exact_mod_cast hc.2
  exact hsmall.not_ge (hbig.trans (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)))

-- The first 5 odd primes give 1001/384 < 8/3, and the first 20 give less than 4.
-- The next primes, respectively 17 and 79, cross these thresholds.
set_option maxHeartbeats 850000 in
private lemma four94 {a m j : ℕ} (ho : Odd m) (ha : a < j) (hj : 2 ≤ j)
    (he : (2^(a+1)-1)*sigma 1 m = 2^j*2^a*m) :
    6 ≤ m.primeFactors.card ∧ (a = 0 ∨ 3 ≤ j → 21 ≤ m.primeFactors.card) := by
  rw [pow_succ] at he
  have h4 (h : a = 0 ∨ 3 ≤ j) : 4*m ≤ sigma 1 m := by
    have hp : 0 < 2^a := by positivity
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^a*2-1 by omega)
    rw [he, ← mul_assoc]
    apply Nat.mul_le_mul_right
    rcases h with rfl | hj'
    · simpa using (show 4 ≤ 2^j from Nat.pow_le_pow_right (by decide : 0 < 2) hj)
    · have hh := Nat.mul_le_mul_right (2^a)
        (show 8 ≤ 2^j from Nat.pow_le_pow_right (by decide : 0 < 2) hj')
      omega
  constructor
  · have h8 : 8*m ≤ 3*sigma 1 m := by
      by_cases h : a = 0 ∨ 3 ≤ j
      · have := h4 h
        omega
      · have ha1 : a = 1 := by omega
        have hj2 : j = 2 := by omega
        subst a j
        exact he.ge
    exact count94 17 5 ho h8 (by decide) (by decide +kernel)
  · intro h
    exact count94 79 20 ho (show 4*m ≤ 1*sigma 1 m by simpa using h4 h)
      (by decide) (by decide +kernel)

-- Adapted from @para1lel's a84 sieve (A386424, #129237), building on
-- @Value-DD, @JeremyDevs and @William7743 (receipt 77330). We use the
-- Euler bound from @para1lel #276900 and keep the exact factor at 3.
set_option maxHeartbeats 850000 in
private lemma nine_compare {D r b c : ℕ} (t s : Finset ℕ) (hD : 1 < D)
    (ht : ∀ p ∈ t, 1 < p) (hs : ∀ p ∈ s, 1 < p ∧ p ≤ D)
    (ho : ∀ p ∈ t, p ∉ s → D ≤ p) (hk : t.card ≤ s.card+r)
    (hc : b * (∏ p ∈ s, p) * D^r < c * (∏ p ∈ s, (p-1)) * (D-1)^r) :
    b * (∏ p ∈ t, p) < c * (∏ p ∈ t, (p-1)) := by
  let w := fun p : ℕ => (p : ℚ) / (p-1 : ℕ)
  have mono {x y : ℕ} (hx : 1 < x) (hxy : x ≤ y) : w y ≤ w x := by
    unfold w
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt (hx.trans_le hxy))
      (by exact_mod_cast Nat.sub_pos_of_lt hx), Nat.cast_sub hx.le,
      Nat.cast_sub (hx.le.trans hxy), Nat.cast_one]
    linarith only [show (x:ℚ) ≤ y by exact_mod_cast hxy]
  have hcD : 1 ≤ w D := by
    rw [show w D = (D:ℚ)/(D-1:ℕ) from rfl, one_le_div (by exact_mod_cast Nat.sub_pos_of_lt hD)]
    exact_mod_cast Nat.sub_le D 1
  have hdiff : (t \ s).card ≤ (s \ t).card + r := by
    have h₁ := card_sdiff_add_card_inter t s
    have h₂ := card_sdiff_add_card_inter s t
    rw [inter_comm] at h₂
    omega
  have hnn (p : ℕ) : 0 ≤ w p := by unfold w; positivity
  have hprod : (∏ p ∈ t, w p) ≤ (∏ p ∈ s, w p) * w D ^ r := by
    rw [← prod_inter_mul_prod_sdiff t s, ← prod_inter_mul_prod_sdiff s t, inter_comm s t,
      mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p _ => hnn p)
    calc
      _ ≤ ∏ _p ∈ t \ s, w D := prod_le_prod (fun p _ => hnn p) fun p hp =>
        mono hD (ho p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
      _ ≤ (∏ _p ∈ s \ t, w D) * w D ^ r := by
        simpa only [prod_const, pow_add] using pow_le_pow_right₀ hcD hdiff
      _ ≤ _ := mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => hnn _) fun p hp =>
        (hs p (mem_sdiff.mp hp).1).elim fun h k => mono h k) (pow_nonneg (hnn D) _)
  have ht0 : 0 < ∏ p ∈ t, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (ht p hp)
  have hs0 : 0 < ∏ p ∈ s, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hs p hp).1
  have hsmall : (b:ℚ) * ((∏ p ∈ s, w p) * w D ^ r) < c := by
    unfold w
    rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, div_pow, div_mul_div_comm,
      ← mul_div_assoc, div_lt_iff₀ (mul_pos (by exact_mod_cast hs0)
        (pow_pos (by exact_mod_cast Nat.sub_pos_of_lt hD) r)), ← mul_assoc, ← mul_assoc]
    exact_mod_cast hc
  have hlt := (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (α := ℚ) b)).trans_lt hsmall
  unfold w at hlt
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← mul_div_assoc,
    div_lt_iff₀ (by exact_mod_cast ht0)] at hlt
  exact_mod_cast hlt

set_option maxHeartbeats 850000 in
private lemma nine_trial {m : ℕ} (D k R r L b c : ℕ) (ds : List ℕ)
    (hm : 0 < m) (ha : c*m ≤ b*sigma 1 m) (ht : ∀ p ∈ m.primeFactors, L ≤ p)
    (hD : 1 < D) (hL : 1 < L) (hd : ∀ d ∈ ds, 0 < d ∧ d ≤ R)
    (hc : let l := (List.range D).filter fun q => L ≤ q &&
            (q.gcd ds.prod == 1 || (q ≤ R && decide (Nat.Prime q)))
          k ≤ l.length ∧ b*l.prod * D^r < c*(l.map (fun q => q-1)).prod * (D-1)^r) :
    k+r+1 ≤ m.primeFactors.card := by
  have hlow : c*(∏ p ∈ m.primeFactors, (p-1)) ≤ b*(∏ p ∈ m.primeFactors, p) := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [← mul_assoc, mul_comm m c, mul_left_comm m b]
    refine (Nat.mul_le_mul_right _ ha).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (euler91 hm)
  by_contra! hk
  let l := (List.range D).filter fun q => L ≤ q &&
    (q.gcd ds.prod == 1 || (q ≤ R && decide (Nat.Prime q)))
  have hn : l.Nodup := List.nodup_range.filter _
  apply hlow.not_gt
  apply nine_compare (r := r) m.primeFactors l.toFinset hD (fun p hp => hL.trans_le (ht p hp))
  · intro p hp
    have hh := List.mem_filter.mp (List.mem_toFinset.mp hp)
    refine ⟨?_, (List.mem_range.mp hh.1).le⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hL.trans_le hh.2.1
  · intro p hp hn'
    by_contra! hlt
    apply hn'
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hlt, ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨ht p hp, ?_⟩
    by_cases hs : p ≤ R
    · exact Or.inr ⟨hs,hpr⟩
    left
    apply Nat.coprime_list_prod_right_iff.mpr
    intro d hmem
    apply hpr.coprime_iff_not_dvd.mpr
    intro hdiv
    exact hs ((Nat.le_of_dvd (hd d hmem).1 hdiv).trans (hd d hmem).2)
  · rw [List.toFinset_card_of_nodup hn]
    exact (Nat.le_of_lt_succ hk).trans (Nat.add_le_add_right hc.1 r)
  · rw [List.prod_toFinset _ hn, List.prod_toFinset _ hn, List.map_id']
    exact hc.2

set_option maxHeartbeats 850000 in
private lemma nine_odd {m : ℕ} (ho : Odd m) (q : ℕ) (hq : q ∈ m.primeFactors) : 3 ≤ q := by
  have h2 : q ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
  have := (Nat.prime_of_mem_primeFactors hq).two_le
  omega

set_option maxHeartbeats 850000 in
private lemma nine_no3 {m : ℕ} (ho : Odd m) (h3 : ¬3 ∣ m)
    (q : ℕ) (hq : q ∈ m.primeFactors) : 4 ≤ q := by
  have hn : q ≠ 3 := by rintro rfl; exact h3 (Nat.dvd_of_mem_primeFactors hq)
  have := nine_odd ho q hq
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 850000 in
private lemma nine_large {m : ℕ} (ho : Odd m) (ha : 25*m ≤ 2*sigma 1 m) :
    2897 ≤ m.primeFactors.card := by
  exact nine_trial 4483 607 61 2289 3 2 25 [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
    ho.pos ha (nine_odd ho) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 850000 in
private lemma nine_free {m : ℕ} (ho : Odd m) (h3 : ¬3 ∣ m) (ha : 9*m ≤ 2*sigma 1 m) :
    291 ≤ m.primeFactors.card := by
  exact nine_trial 1913 290 43 0 4 2 9 [2,3,5,7,11,13,17,19,23,29,31,37,41,43]
    ho.pos ha (nine_no3 ho h3) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 850000 in
private lemma nine_once {m : ℕ} (ho : Odd m) (h3 : 3 ∣ m) (hl : m.factorization 3 < 2)
    (ha : 9*m ≤ 2*sigma 1 m) : 58 ≤ m.primeFactors.card := by
  obtain ⟨k,rfl⟩ := h3
  have hpr : Nat.Prime 3 := by decide
  have hk : Odd k := (Nat.odd_mul.mp ho).2
  have hn : ¬3 ∣ k := by
    intro hd
    apply hl.not_ge
    exact (hpr.pow_dvd_iff_le_factorization ho.pos.ne').mp (by rw [pow_two]; exact mul_dvd_mul_left 3 hd)
  have hs : sigma 1 3 = 4 := by
    simpa [sum_range_succ] using sigma_one_apply_prime_pow hpr (i := 1)
  rw [isMultiplicative_sigma.map_mul_of_coprime (hpr.coprime_iff_not_dvd.mpr hn), hs] at ha
  have hlower : 57 ≤ k.primeFactors.card := by
    exact nine_trial 277 56 13 0 4 8 27 [2,3,5,7,11,13] hk.pos (by omega)
      (nine_no3 hk hn) (by decide) (by decide) (by decide) (by decide +kernel)
  have hmem : 3 ∉ k.primeFactors := fun h => hn (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul hpr.ne_zero hk.pos.ne', hpr.primeFactors, singleton_union,
    card_insert_of_notMem hmem]
  exact Nat.add_le_add_right hlower 1

set_option maxHeartbeats 850000 in
private lemma nine_abundance {a m P : ℕ}
    (he : (2^(a+1)-1)*sigma 1 m = P*2^a*m) : P*m ≤ 2*sigma 1 m := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^a by positivity)
  rw [← mul_assoc, mul_comm (2^a) P, ← he, ← mul_assoc, ← pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

set_option maxHeartbeats 850000 in
private lemma nine94 {a m p j : ℕ} (ho : Odd m) (hp : p.Prime) (hop : Odd p) (hj : 2 ≤ j)
    (hl : m.factorization p < j) (he : (2^(a+1)-1)*sigma 1 m=p^j*2^a*m) :
    58 ≤ m.primeFactors.card := by
  have ha := nine_abundance he
  by_cases h25 : 25 ≤ p^j
  · exact le_trans (by decide : 58 ≤ 2897) (nine_large ho ((Nat.mul_le_mul_right m h25).trans ha))
  have h3 : p = 3 := by
    have h5 : p < 5 := by
      by_contra! h
      exact h25 ((Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right hp.pos hj))
    have := hp.two_le
    obtain ⟨r,hr⟩ := hop
    omega
  subst p
  have h2 : j = 2 := by
    by_contra! h
    exact h25 (le_trans (by decide : 25 ≤ 3^3) (Nat.pow_le_pow_right hp.pos (by omega)))
  subst j
  by_cases h : 3 ∣ m
  · exact nine_once ho h hl ha
  exact le_trans (by decide : 58 ≤ 291) (nine_free ho h ha)

def H1 : Prop :=
  ∀ h : ℕ, Odd h → (∀ r ∈ h.primeFactors, 2 ≤ h.factorization r) →
    let k := h.primeFactors.card
    ∀ a ∈ Icc 0 (k+2),
    let C := (2^(a+1)-1)*sigma 1 h
    let l := 2*k+6
    let t := (fun x : ℕ => C*sigma 1 x / Nat.gcd (C*sigma 1 x) (2^l*h))^[l] 1
    let m := h*t
    let j := Nat.log 2 (C*sigma 1 t / (2^a*m))
    let b := m.primeFactors.card
    Squarefree t → Odd t → h.Coprime t → t.primeFactors.card ≤ l →
    2 ≤ j → a < j → j ≤ k+3 → 6 ≤ b → (a=0 ∨ 3≤j → 21 ≤ b) →
    sigma 1 m ≤ (2^j*2^a*b+1)^(2^(b*2)) → C*sigma 1 t ≠ 2^j*2^a*h*t

def H2 : Prop :=
  ∀ a h p j : ℕ, Odd h → (∀ r ∈ h.primeFactors, 2 ≤ h.factorization r) →
    p.Prime → Odd p → 2≤j → p^j ≤ h.primeFactors.card+a+2 →
    let C := (2^(a+1)-1)*sigma 1 h
    let t := (fun x : ℕ => C*sigma 1 x / Nat.gcd (C*sigma 1 x) (p^j*2^a*h))^[a] 1
    let m := h*t
    let b := m.primeFactors.card
    Squarefree t → Odd t → h.Coprime t → t.primeFactors.card ≤ a →
    m.factorization p < j → 58 ≤ b → (¬3 ∣ m → 291 ≤ b) → (25 ≤ p^j → 2897 ≤ b) →
    2^a ≤ (p^j*b+2+p^j)^(2^(b*2)) → sigma 1 m ≤ (p^j*2^a*b+1)^(2^(b*2)) →
    C*sigma 1 t ≠ p^j*2^a*h*t

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a323653_R1.H1 := by
  intro h1 h2 n p j hn hp hj he
  change sigma 1 n = p^j*n at he
  by_contra! hl
  have hn0 : 0<n := by omega
  have split : ∃ a m : ℕ, n=2^a*m ∧ Odd m ∧ (2^(a+1)-1)*sigma 1 m=p^j*2^a*m := by
    by_cases hev : Even n
    · obtain ⟨a,m,hnm,_,ho,h⟩ := setup92 hn0 hev he
      exact ⟨a,m,hnm,ho,h⟩
    · exact ⟨0,n,by simp,Nat.not_even_iff_odd.mp hev,by simpa using he⟩
  obtain ⟨a,m,hm,ho,h⟩ := split
  obtain ⟨ha,hf⟩ := exp94 hn0 hm hp ho hl
  have hM : 2^(a+1)-1+1=2*2^a := by
    rw [pow_succ']
    exact Nat.sub_add_cancel (show 0 < 2*2^a by positivity)
  have hm' : Odd (2^(a+1)-1) := ⟨2^a-1,by omega⟩
  have hcap := fixed92 ho (show 0<2^a by positivity) (pow_pos hp.pos j) hm' h
  obtain ⟨u,t,rfl,hu,hs,hc,hr,_⟩ := split91 ho.pos
  have ht := ho.of_dvd_nat (dvd_mul_left t u)
  have hou := ho.of_dvd_nat (dvd_mul_right u t)
  have hct := (split94 ho hc hs h).2.2
  by_cases heq : p = 2
  · subst p
    have hlt := ha rfl
    obtain ⟨hlj,hlt',hrec,hlog⟩ := two_recover94 ho hc hs hlt h
    obtain ⟨hb,hb'⟩ := four94 ho hlt hj h
    specialize h1 u hou hr a (mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩)
    dsimp only at h1
    rw [hrec,hlog] at h1
    exact h1 hs ht hc hlt' hj hlt hlj hb hb' hcap hct
  · have hop := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left heq)
    obtain ⟨hlt,hpk,hrec⟩ := odd_recover94 ho hc hs hp hop h
    have h9 : 9 ≤ p^j := by
      have := hp.two_le
      exact (Nat.pow_le_pow_left (show 3≤p by omega) 2).trans (Nat.pow_le_pow_right hp.pos hj)
    specialize h2 a u p j hou hr hp hop hj hpk
    dsimp only at h2
    rw [hrec] at h2
    exact h2 hs ht hc hlt hf (nine94 ho hp hop hj hf h)
      (fun h3 => nine_free ho h3 ((Nat.mul_le_mul_right _ h9).trans (nine_abundance h)))
      (fun h25 => nine_large ho ((Nat.mul_le_mul_right _ h25).trans (nine_abundance h)))
      (dyadic94 ho hp hf h hop) hcap hct

end OMA.R_oeis_a323653_R1_H1_R1

