import OMAReductions.R_oeis_a323653_R1

/-!
# Prime abundancy absent from the support

Credit to Antti Karttunen, Sudharsan Rajendiran, @baenregod (#125650),
and @PetrouilFan (note 2396881) for pointing out the odd perfect slice.
The reciprocal product estimates and simple-prime iteration adapt
@para1lel #277032 and #277072. We do not assume Conjecture 1(c).

Write n = 2^a h t with odd h supported on repeated primes, and t the
product of the simple odd primes. For j distinct odd primes, put
A = ((j+2)j+2)^(2^(2j)). We prove 2^a ≤ A and an explicit bound for n.
Indeed if 2^a reaches the adaptive threshold, integer separation forces
an approximation to the reciprocal abundancy of the odd part to be 2/p.
The largest prime approximated by (r−1)/r would have to divide p. Since
p is absent, only exact blocks remain, contradicting oddness for a>0.

Conversely, given a,h, we need only try p ≤ ω(h)+a+3. Recover t by a+1
gcd steps, with no factor search for t. The two remaining uniform bounds
concern the odd and even scans respectively. In each scan the search at a
fixed value of the quantity to be bounded is finite.
-/

namespace OMA.R_oeis_a323653_R1_H4_R1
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
private lemma dyadic93 {a m K : ℕ} (ho : Odd m) (hk : K.Prime) (hkm : ¬ K ∣ m)
    (he : (2^(a+1)-1)*sigma 1 m=K*2^a*m)
    (hodd : Odd K) :
    2^a ≤ (K*m.primeFactors.card+2)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (K*m.primeFactors.card+2) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  rw [mul_one] at hU
  have hp : 0<U := by omega
  by_cases hsmall : 2^a < U
  · exact hsmall.le.trans hmax
  obtain ⟨hy,hyw,hg⟩ := cut92 ho hp
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  have hden := (Nat.mul_le_mul (le_refl (K*m.primeFactors.card+2))
    (hyw.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))).trans hprod
  have hA : 0<2^a := by positivity
  have hM : 2^(a+1)-1+1=2*2^a := by rw [pow_succ'];omega
  have exactRatio := distance92 ho hk.pos hA he hM hy (not_lt.mp hsmall) hden hg
  have hl' : ∀ p ∈ m.primeFactors, p ∣ K → sigma 1 (p^m.factorization p) ≤ U :=
    fun p hq hd => False.elim (hkm (by
      have h := (hk.dvd_iff_eq (Nat.prime_of_mem_primeFactors hq).ne_one).mp hd
      exact h ▸ Nat.dvd_of_mem_primeFactors hq))
  obtain ⟨u,v,hm,_,heq,_⟩ := prefix92 ho hl' exactRatio
  have hodd' := hodd.mul (ho.of_dvd_nat (show u ∣ m from ⟨v,hm⟩))
  rw [← heq] at hodd'
  rw [Nat.odd_iff] at hodd'
  omega

set_option maxHeartbeats 850000 in
private lemma cap93 {m K a J : ℕ} (ho : Odd m) (hk : K.Prime) (hkm : ¬ K ∣ 2^a*m)
    (he : (2^(a+1)-1)*sigma 1 m=K*2^a*m) (hj : m.primeFactors.card ≤ J) :
    let A := ((J+2)*J+2)^(2^(J*2))
    2^a ≤ A ∧ 2^a*m ≤ A*((J+2)*A*J+1)^(2^(J*2)) := by
  intro A
  have hp : 0<2^a := by positivity
  have hM : 2^(a+1)-1+1=2*2^a := by rw [pow_succ'];omega
  have hm : Odd (2^(a+1)-1) := ⟨2^a-1,by omega⟩
  have hK := (multiplier92 ho hp (by omega) he).trans (Nat.add_le_add_right hj 2)
  have hd : 2^a ≤ A := by
    by_cases h : a=0
    · rw [h,pow_zero]; unfold A;exact Nat.one_le_pow _ _ (by omega)
    have hodd : Odd K := Nat.odd_iff.mpr <| hk.eq_two_or_odd.resolve_left (fun e => hkm (by
      rw [e];exact dvd_mul_of_dvd_left (dvd_pow_self 2 h) _))
    refine (dyadic93 ho hk (fun e => hkm (dvd_mul_of_dvd_right e _)) he hodd).trans ?_
    unfold A
    gcongr
    all_goals omega
  refine ⟨hd, Nat.mul_le_mul hd ?_⟩
  have hle : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self m ho.pos.ne')
  refine hle.trans ((fixed92 ho hp hk.pos hm he).trans ?_)
  gcongr
  all_goals omega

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
private lemma pack93 {a h t p : ℕ} (ho : Odd (h*t)) (hp : p.Prime) (hc : h.Coprime t)
    (hs : Squarefree t) (he : (2^(a+1)-1)*sigma 1 (h*t)=p*2^a*(h*t)) :
    t.primeFactors.card ≤ a+1 ∧ p ≤ h.primeFactors.card+a+3 ∧
    (fun x : ℕ => ((2^(a+1)-1)*sigma 1 h*sigma 1 x) /
      Nat.gcd ((2^(a+1)-1)*sigma 1 h*sigma 1 x) (p*2^a*h))^[a+1] 1 = t := by
  have ht := ho.of_dvd_nat (dvd_mul_left t h)
  have hh := ho.of_dvd_nat (dvd_mul_right h t)
  have hM : 2^(a+1)-1 < 2*2^a := by rw [pow_succ']; exact Nat.sub_lt (by positivity) Nat.one_pos
  have hmul := multiplier92 ho (show 0<2^a by positivity) hM he
  rw [hc.primeFactors_mul,card_union_of_disjoint hc.disjoint_primeFactors] at hmul
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,← mul_assoc,← mul_assoc (p*2^a)] at he
  have hd : 2^t.primeFactors.card ∣ p*2^a := by
    apply ((Nat.coprime_two_left.mpr ho).pow_left _).dvd_of_dvd_mul_right
    rw [← mul_assoc (p*2^a),← he]
    exact dvd_mul_of_dvd_right (odd_budget hs ht) _
  have hj : t.primeFactors.card ≤ a+1 := by
    by_cases heq : p=2
    · rw [heq,← pow_succ'] at hd
      exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp hd
    have cop := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm heq)
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp
      ((cop.pow_left _).dvd_of_dvd_mul_left hd)
    omega
  refine ⟨hj,by omega,tail_iteration (l:=0) hs ht (Nat.mul_pos (Nat.mul_pos hp.pos (by positivity)) hh.pos) ?_ hj⟩
  simpa only [pow_zero,mul_one] using he

-- Adapted from @para1lel's super_geom_odd, super_square, super_geom_pair and
-- super_euler for oeis-a061652.R1.H1.R1. The parity argument comes from
-- @para1lel's odd_sigma_square for oeis-a339599.R1.H2.R1. For the Euler form
-- see Tomohiro Yamada, On finiteness of odd superperfect numbers (2020),
-- p. 260, observation preceding Corollary 1.5, doi:10.5802/jtnb.1121.
set_option maxHeartbeats 850000 in
private lemma geom_odd93 {q : ℕ} (hq : Odd q) (a : ℕ) :
    Odd (∑ i ∈ range (a + 1), q ^ i) ↔ Even a := by
  rw [odd_sum_iff_odd_card_odd, filter_eq_self.mpr (fun i _ => hq.pow),
    card_range, Nat.odd_add_one, Nat.not_odd_iff_even]

set_option maxHeartbeats 850000 in
private lemma geom_pair93 (q k : ℕ) :
    (∑ i ∈ range (2 * k), q ^ i) = (q + 1) * ∑ i ∈ range k, (q ^ 2) ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, pow_succ, pow_mul]
    ring

set_option maxHeartbeats 850000 in
private lemma odd_shape93 {n p : ℕ} (ho : Odd n) (hp : p.Prime) (he : sigma 1 n = p*n) :
    (p=2 ∧ ∃ q ∈ n.primeFactors, q%4=1 ∧ n.factorization q%4=1 ∧
      ∀ r ∈ n.primeFactors, r ≠ q → Even (n.factorization r)) ∨ (Odd p ∧ IsSquare n) := by
  let f := fun q : ℕ => ∑ i ∈ range (n.factorization q + 1), q ^ i
  rw [sigma_one_apply, Nat.sum_divisors ho.pos.ne'] at he
  change n.primeFactors.prod f = p * n at he
  have hodd (r : ℕ) (hr : r ∈ n.primeFactors) : Odd r :=
    ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
  by_cases hp2 : p = 2
  · rw [hp2] at he
    have h2 : 2 ∣ n.primeFactors.prod f := by rw [he]; exact dvd_mul_right _ _
    obtain ⟨q, hq, hq2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff f).mp h2
    have hqo := hodd q hq
    have hexp : Odd (n.factorization q) := by
      apply Nat.not_even_iff_odd.mp
      intro ht
      exact Nat.not_even_iff_odd.mpr ((geom_odd93 hqo _).mpr ht) (even_iff_two_dvd.mpr hq2)
    obtain ⟨t, ht⟩ := hexp.exists_bit1
    have hqodd := Nat.odd_iff.mp hqo
    have hsplit : (q+1)/2 * (∑ i ∈ range (t + 1), (q ^ 2) ^ i) *
        (n.primeFactors.erase q).prod f = n := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [← mul_assoc, ← mul_assoc, show 2 * ((q+1)/2) = q+1 by omega,
        ← geom_pair93, ← he, ← mul_prod_erase _ f hq]
      simp only [f, ht, Nat.mul_succ]
    rw [← hsplit, Nat.odd_mul, Nat.odd_mul] at ho
    have hhalf := Nat.odd_iff.mp ho.1.1
    have htEven := Nat.even_iff.mp ((geom_odd93 hqo.pow t).mp ho.1.2)
    refine Or.inl ⟨hp2, q, hq, by omega, by omega, ?_⟩
    intro r hr hrq
    exact (geom_odd93 (hodd r hr) _).mp
      (ho.2.of_dvd_nat (dvd_prod_of_mem f (mem_erase.mpr ⟨hrq, hr⟩)))
  · have hpo := hp.odd_of_ne_two hp2
    have hs : Odd (n.primeFactors.prod f) := he.symm ▸ hpo.mul ho
    refine Or.inr ⟨hpo, ?_⟩
    rw [Nat.prod_primeFactors_pow_factorization ho.pos.ne']
    refine isSquare_prod _ fun r hr => ?_
    exact ((geom_odd93 (hodd r hr) _).mp (hs.of_dvd_nat (dvd_prod_of_mem f hr))).isSquare_pow r

-- On a proper coprime split, the divisors v and v/r give a test for
-- the next prime, with equality precisely when v is prime.
set_option maxHeartbeats 850000 in
private lemma block93 {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (he : sigma 1 m = p*m) :
    ∀ u v : ℕ, m = u*v → 1 < u → 1 < v → u.Coprime v →
      (¬ u ∣ sigma 1 u ∨ ¬ v ∣ sigma 1 v) ∧
      (∀ r ∈ v.primeFactors, p*u ≤ (r+1)*(p*u-sigma 1 u) ∧
        (p*u = (r+1)*(p*u-sigma 1 u) ↔ v = r)) := by
  have twoDiv (n d : ℕ) (hd : d ∣ n) (hlt : d < n) :
      n+d ≤ sigma 1 n ∧ (n+d = sigma 1 n → d = 1) := by
    have hn : n ≠ 0 := (lt_of_le_of_lt (Nat.zero_le d) hlt).ne'
    have hself : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hn⟩
    have hmem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd, hn⟩
    have herase := mem_erase.mpr ⟨hlt.ne, hmem⟩
    rw [sigma_one_apply, ← add_sum_erase _ (fun i => i) hself,
      ← add_sum_erase _ (fun i => i) herase, ← add_assoc]
    refine ⟨Nat.le_add_right _ _, fun heq => ?_⟩
    by_contra hne
    have h1 : 1 < n := lt_of_le_of_lt (Nat.pos_of_mem_divisors hmem) hlt
    have hone : 1 ∈ (n.divisors.erase n).erase d :=
      mem_erase.mpr ⟨Ne.symm hne, mem_erase.mpr ⟨h1.ne, Nat.one_mem_divisors.mpr hn⟩⟩
    have hpos := single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hone
    omega
  intro u v huv hu hv hc
  have hsu : u < sigma 1 u := (twoDiv u 1 (one_dvd _) hu).1
  have hsv : v < sigma 1 v := (twoDiv v 1 (one_dvd _) hv).1
  constructor
  · by_contra! ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hab : p = a*b := by
      apply Nat.eq_of_mul_eq_mul_right hm
      rw [← he, huv, isMultiplicative_sigma.map_mul_of_coprime hc, ha, hb,
        mul_mul_mul_comm u a v b, mul_comm (u*v)]
    rcases (Nat.prime_iff.mp hp).irreducible.isUnit_or_isUnit hab with ha1 | hb1
    · exact hsu.ne' (by simpa [Nat.isUnit_iff.mp ha1] using ha)
    · exact hsv.ne' (by simpa [Nat.isUnit_iff.mp hb1] using hb)
  · intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    obtain ⟨w, hrw⟩ := Nat.dvd_of_mem_primeFactors hr
    have hw : 0 < w := (Nat.mul_pos_iff_of_pos_left hrp.pos).mp
      (hrw ▸ (show 0 < v by omega))
    have hwv : w < v := by
      rw [hrw]
      simpa using (Nat.mul_lt_mul_right hw).mpr hrp.one_lt
    obtain ⟨hbound, hunit⟩ := twoDiv v w ⟨r, hrw.trans (mul_comm _ _)⟩ hwv
    have hs : 0 < sigma 1 u := by omega
    have hle := Nat.mul_le_mul_left (sigma 1 u) hbound
    have hiff : sigma 1 u * (v+w) = sigma 1 u * sigma 1 v ↔ v = r := by
      rw [Nat.mul_left_cancel_iff hs]
      refine ⟨fun h => by simpa [hunit h] using hrw, fun h => ?_⟩
      have hw1 : w = 1 := by
        apply Nat.eq_of_mul_eq_mul_left hrp.pos
        rw [← hrw, h, mul_one]
      rw [hw1, h, sigma_one_apply, hrp.divisors, sum_pair hrp.one_lt.ne, add_comm]
    have hprod : sigma 1 u * sigma 1 v = p*u*v := by
      rw [← isMultiplicative_sigma.map_mul_of_coprime hc, mul_assoc p, ← huv, he]
    have hid : (r+1)*(p*u-sigma 1 u)*w =
        p*u*w + sigma 1 u * sigma 1 v - sigma 1 u * (v+w) := by
      rw [mul_right_comm (r+1), add_mul, one_mul, ← hrw, Nat.mul_sub,
        mul_comm (v+w) (p*u), mul_comm (v+w) (sigma 1 u), mul_add, ← hprod, add_comm]
    rw [← Nat.mul_le_mul_right_iff hw, ← Nat.mul_right_cancel_iff hw, hid]
    omega

def H1 : Prop :=
  ∃ B : ℕ, ∀ h : ℕ, Odd h → (∀ r ∈ h.primeFactors, 2 ≤ h.factorization r) →
    let k := h.primeFactors.card
    ∀ p ∈ Icc 2 (k+3), p.Prime →
    let t := sigma 1 h / Nat.gcd (sigma 1 h) (p*h)
    let n := h*t
    Squarefree t → h.Coprime t → Odd t → t.primeFactors.card ≤ 1 →
    1<n → ¬p ∣ n → sigma 1 n = p*n →
    ((p=2 ∧ ∃ q ∈ n.primeFactors, q%4=1 ∧ n.factorization q%4=1 ∧
        ∀ r ∈ n.primeFactors, r ≠ q → Even (n.factorization r)) ∨
      (Odd p ∧ IsSquare n)) →
    n ≤ ((k+3)*(k+1)+1)^(2^((k+1)*2)) → k ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ a h : ℕ, 1 ≤ a → Odd h → (∀ r ∈ h.primeFactors, 2 ≤ h.factorization r) →
    let k := h.primeFactors.card
    ∀ p ∈ Icc 3 (k+a+3), p.Prime →
    let C := (2^(a+1)-1)*sigma 1 h
    let t := (fun x : ℕ => C*sigma 1 x / Nat.gcd (C*sigma 1 x) (p*2^a*h))^[a+1] 1
    let n := 2^a*(h*t)
    let j := k+t.primeFactors.card
    let A := ((j+2)*j+2)^(2^(j*2))
    Squarefree t → h.Coprime t → Odd t → t.primeFactors.card ≤ a+1 →
    2^a ≤ A → n ≤ A*((j+2)*A*j+1)^(2^(j*2)) →
    (∀ u v : ℕ, n = u*v → 1 < u → 1 < v → u.Coprime v →
      (¬ u ∣ sigma 1 u ∨ ¬ v ∣ sigma 1 v) ∧
      (∀ r ∈ v.primeFactors, p*u ≤ (r+1)*(p*u-sigma 1 u) ∧
        (p*u = (r+1)*(p*u-sigma 1 u) ↔ v = r))) →
    ¬p ∣ n → sigma 1 n = p*n → j ≤ B

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_oeis_a323653_R1.H4 := by
  rintro ⟨B,h1⟩ ⟨D,h2⟩
  let J := max (B+1) D
  let A := ((J+2)*J+2)^(2^(J*2))
  apply (Set.finite_Iic (A*((J+2)*A*J+1)^(2^(J*2)))).subset
  rintro n ⟨hn,p,hp,hpn,he⟩
  change sigma 1 n = p*n at he
  have hn0 : 0<n := by omega
  by_cases hev : Even n
  · obtain ⟨a,m,rfl,ha,ho,heq⟩ := setup92 hn0 hev he
    obtain ⟨h,t,rfl,hh,hs,hc,hr,hj⟩ := split91 ho.pos
    have ht := ho.of_dvd_nat (dvd_mul_left t h)
    have hho := ho.of_dvd_nat (dvd_mul_right h t)
    have hgt : 3 ≤ p := by
      have hle := hp.two_le
      have hne : p ≠ 2 := fun e => hpn (e.symm ▸ even_iff_two_dvd.mp hev)
      omega
    obtain ⟨hlt,hpk,hrec⟩ := pack93 ho hp hc hs heq
    obtain ⟨hA,hcap⟩ := cap93 ho hp hpn heq hj.le
    specialize h2 a h ha hho hr p (mem_Icc.mpr ⟨hgt,hpk⟩) hp
    dsimp only at h2
    rw [hrec] at h2
    have hle := h2 hs hc ht hlt hA hcap (block93 hn0 hp he) hpn he
    exact (cap93 ho hp hpn heq (hj.le.trans (hle.trans (le_max_right (B+1) D)))).2
  · have ho := Nat.not_even_iff_odd.mp hev
    obtain ⟨h,t,rfl,hh,hs,hc,hr,hj⟩ := split91 hn0
    have ht := ho.of_dvd_nat (dvd_mul_left t h)
    have hho := ho.of_dvd_nat (dvd_mul_right h t)
    have heq : (2^(0+1)-1)*sigma 1 (h*t)=p*2^0*(h*t) := by simpa using he
    obtain ⟨hlt,hpk,hrec⟩ := pack93 ho hp hc hs heq
    have hrec' : sigma 1 h / Nat.gcd (sigma 1 h) (p*h) = t := by
      simpa [Function.iterate_one] using hrec
    have hcap : h*t ≤ ((h.primeFactors.card+3)*(h.primeFactors.card+1)+1)^(2^((h.primeFactors.card+1)*2)) := by
      have hle : h*t ≤ sigma 1 (h*t) := by
        rw [sigma_one_apply]
        exact single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors_self _ hn0.ne')
      refine hle.trans ((fixed92 ho (show 0<(1:ℕ) by decide) hp.pos (show Odd 1 from odd_one)
        (by simpa using he)).trans ?_)
      rw [mul_one]
      gcongr
      all_goals omega
    specialize h1 h hho hr p (mem_Icc.mpr ⟨hp.two_le,by omega⟩) hp
    dsimp only at h1
    rw [hrec'] at h1
    have hb := h1 hs hc ht hlt hn hpn he (odd_shape93 ho hp he) hcap
    have hj' : (h*t).primeFactors.card ≤ J := by unfold J;omega
    have hpn' : ¬p ∣ 2^0*(h*t) := by simpa using hpn
    simpa only [Set.mem_Iic,A,pow_zero,one_mul] using (cap93 ho hp hpn' heq hj').2

end OMA.R_oeis_a323653_R1_H4_R1

