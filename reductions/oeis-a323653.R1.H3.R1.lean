import OMAReductions.R_oeis_a323653_R1

/-!
# A323653, two missing primes

Antti Karttunen's least missing prime condition, following @baenregod
(#125650). The separate statement by thatnealpatel in
Proofs/Sorry/Enumerative/MultiperfectCongruence.lean records conditional
and numerical results. We adapt @para1lel #276023 (following @William7743,
receipt 77330), #277284 and #277426.

In a counterexample remove the largest prime power r^e, leaving W.
Writing S = σ(W), we get p = ⌊S/W⌋+1 and D = pW−S. The numerator U of
S/W in lowest terms is r^e if the final block supplies p, and p r^e
otherwise. Both searches have only W free. We use (pW−1)/D for r,
which works even at exponent one. A height bound makes each search
finite at fixed support. Uniform exclusions still have to be proved.
-/

namespace OMA.R_oeis_a323653_R1_H3_R1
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

set_option maxHeartbeats 850000 in
private lemma height95 {n p : ℕ} (hn : 1<n) (hp : p.Prime) (hp0 : ¬p∣n) (he : sigma 1 n=p*n) :
    let j := n.primeFactors.card
    let A := ((j+2)*j+2)^(2^(j*2))
    2^n.factorization 2 ≤ A ∧ n ≤ A*((j+2)*A*j+1)^(2^(j*2)) := by
  have split : ∃ a m : ℕ, n=2^a*m ∧ Odd m ∧ (2^(a+1)-1)*sigma 1 m=p*2^a*m := by
    by_cases hev : Even n
    · obtain ⟨a,m,h,_,ho,h'⟩ := setup92 (by omega) hev he
      exact ⟨a,m,h,ho,h'⟩
    · exact ⟨0,n,by simp,Nat.not_even_iff_odd.mp hev,by simpa using he⟩
  obtain ⟨a,m,rfl,ho,h⟩ := split
  have hj := card_le_card (Nat.primeFactors_mono (dvd_mul_left m (2^a)) hn.ne_zero)
  have hx := cap93 ho hp hp0 h hj
  have h2 : (2^a*m).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) ho.pos.ne', Finsupp.add_apply, Nat.factorization_pow,
        Finsupp.smul_apply, Nat.prime_two.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr ho))]
    simp
  simpa only [h2] using hx

set_option maxHeartbeats 850000 in
private lemma multiplier_max {m K r : ℕ} (hm : 0 < m) (hr : r ∈ m.primeFactors)
    (hmax : ∀ p ∈ m.primeFactors, p ≤ r) (he : sigma 1 m = K * m) :
    K ≤ m.primeFactors.card + 1 ∧ m.primeFactors.card + 1 ≤ r := by
  have hcard (s : Finset ℕ) (hs : s ⊆ m.primeFactors) (p : ℕ) (hp : p ∈ s)
      (hle : ∀ q ∈ s, q ≤ p) : s.card + 1 ≤ p := by
    have hp2 := (Nat.prime_of_mem_primeFactors (hs hp)).two_le
    have hsub : s ⊆ Icc 2 p := fun q hq =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (hs hq)).two_le, hle q hq⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    omega
  refine ⟨?_, hcard _ (Subset.refl _) r hr hmax⟩
  have bound (s : Finset ℕ) (hs : s ⊆ m.primeFactors) :
      (∏ p ∈ s, ∑ i ∈ range (m.factorization p + 1), p ^ i) ≤
        (s.card + 1) * ∏ p ∈ s, p ^ m.factorization p := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert p s hlt ih =>
      have hp : p ∉ s := fun h => (hlt p h).false
      have hc := hcard _ hs p (mem_insert_self _ _) (by
        intro q hq
        rcases mem_insert.mp hq with rfl | h
        · exact le_rfl
        · exact (hlt q h).le)
      rw [card_insert_of_notMem hp] at hc
      have hg : (∑ i ∈ range (m.factorization p), p ^ i) * (s.card + 1) ≤
          p ^ m.factorization p := by
        refine (Nat.mul_le_mul_left _ (show s.card + 1 ≤ p - 1 by omega)).trans ?_
        rw [geom_sum_mul_of_one_le (show 1 ≤ p by omega)]
        exact Nat.sub_le _ _
      rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp]
      refine (Nat.mul_le_mul_left _ (ih ((subset_insert _ _).trans hs))).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      apply Nat.mul_le_mul_right
      rw [sum_range_succ, add_mul, add_one_mul, add_comm ((s.card + 1) * _),
        mul_comm (s.card + 1)]
      exact Nat.add_le_add_right hg _
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [← he, sigma_one_apply, Nat.sum_divisors hm.ne']
  simpa only [← Nat.prod_primeFactors_pow_factorization hm.ne'] using
    bound m.primeFactors (Subset.refl _)

-- Quotient idea from @William7743 (LTS receipt 77330), building on @Value-DD #129237.
set_option maxHeartbeats 850000 in
private lemma exact_block {A W K r e : ℕ} (hA : 0 < A) (hw : 0 < W) (hk : 3 ≤ K)
    (hr : r.Prime) (hkr : K ≤ r) (he : 1 ≤ e) (heq : A * sigma 1 (r ^ e) = K * W * r ^ e) :
    let D := K * W - A
    let H := K * W - D*r
    0 < D ∧ K = A / W + 1 ∧ r = (K * W-1) / D ∧ 0 < H ∧ H ≤ D ∧
      H * r^e = A ∧ e = Nat.log r (A / H) ∧ H * sigma 1 (r^e) = K*W := by
  intro D
  let S := ∑ i ∈ range e, r ^ i
  intro H
  have hS : 1 ≤ S := by
    simpa only [sum_range_one,pow_zero] using
      sum_le_sum_of_subset (f := fun i => r ^ i) (range_mono he)
  have hfull := heq
  have hgeom : S * r + 1 = S + r ^ e := by
    calc
      _ = ∑ i ∈ range (e + 1), r ^ i := by
        rw [sum_range_succ']
        simp only [S, sum_mul, pow_succ, pow_zero]
      _ = _ := sum_range_succ _ _
  rw [sigma_one_apply_prime_pow hr, sum_range_succ, mul_add] at heq
  have hDS : A * S = D * r ^ e := by
    unfold D
    rw [Nat.sub_mul, ← heq, Nat.add_sub_cancel]
  have hD : 0 < D := by
    have hp : 0 < D * r ^ e := hDS ▸ Nat.mul_pos hA (by omega : 0 < S)
    exact Nat.pos_of_mul_pos_right hp
  have hkey : D * r * r ^ e + A = K * W * r ^ e := by
    calc
      _ = A * (S * r + 1) := by rw [mul_right_comm D, ← hDS, mul_add, mul_one, mul_assoc]
      _ = _ := by rw [hgeom, mul_add]; exact heq
  have hDr : D * r < K * W := Nat.lt_of_mul_lt_mul_right (by
    exact (Nat.lt_add_of_pos_right hA).trans_eq hkey)
  have hDW : D < W := by
    apply Nat.lt_of_mul_lt_mul_right (a := K)
    rw [mul_comm W]
    exact (Nat.mul_le_mul_left D hkr).trans_lt hDr
  have hK : A / W = K - 1 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hw, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ K)]
      omega
    · rw [Nat.le_div_iff_mul_le hw, Nat.sub_mul, one_mul]
      omega
  let R := K * W - D * r
  have hR : 0 < R := Nat.sub_pos_of_lt hDr
  have hRA : R * r ^ e = A := by
    unfold R
    rw [Nat.sub_mul, ← hkey, Nat.add_sub_cancel_left]
  have hRS : R * S = D := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hr.pos e)
    rw [mul_right_comm R, hRA, hDS]
  have hRD : R ≤ D := (Nat.le_mul_of_pos_right R hS).trans_eq hRS
  have hq : (K * W-1) / D = r := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; omega
    · rw [add_mul, one_mul, mul_comm r]
      unfold R at hRD
      omega
  refine ⟨hD, by omega, hq.symm, hR, hRD, hRA, ?_, ?_⟩
  · rw [Nat.div_eq_of_eq_mul_right hR hRA.symm, Nat.log_pow hr.one_lt]
  · apply Nat.eq_of_mul_eq_mul_right (pow_pos hr.pos e)
    rw [mul_right_comm, show H * r^e = A from hRA, hfull]

set_option maxHeartbeats 850000 in
private lemma largest95 {n p : ℕ} (hn : 1<n) (hpn : ¬p∣n)
    (he : sigma 1 n=p*n) :
    ∃ W r e : ℕ, 0<W ∧ r.Prime ∧ p<r ∧ 0<e ∧ W.Coprime r ∧ n=W*r^e ∧
    (∀ s ∈ W.primeFactors, s<r) ∧ sigma 1 W*sigma 1 (r^e)=p*W*r^e := by
  have hs := Nat.nonempty_primeFactors.mpr hn
  let r := n.primeFactors.max' hs
  have hr : r ∈ n.primeFactors := max'_mem _ hs
  have hmax : ∀ s ∈ n.primeFactors, s ≤ r := fun s hs' => le_max' _ _ hs'
  have hn' : 0<n := by omega
  obtain ⟨hc,hrc⟩ := multiplier_max hn' hr hmax he
  have hpr : p<r := lt_of_le_of_ne (hc.trans hrc) (by
    intro e;apply hpn;rw [e];exact Nat.dvd_of_mem_primeFactors hr)
  have hprime := Nat.prime_of_mem_primeFactors hr
  let W := ordCompl[r] n
  have hw : 0<W := Nat.ordCompl_pos r hn'.ne'
  have hd : W ∣ n := Nat.ordCompl_dvd n r
  have hco : W.Coprime r := (Nat.coprime_ordCompl hprime hn.ne_zero).symm
  have hfact : n=W*r^n.factorization r := by
    rw [mul_comm];exact (Nat.ordProj_mul_ordCompl_eq_self n r).symm
  refine ⟨W,r,n.factorization r,hw,hprime,hpr,
    hprime.factorization_pos_of_dvd hn.ne_zero (Nat.dvd_of_mem_primeFactors hr),hco,hfact,?_,?_⟩
  · intro s hsw
    refine lt_of_le_of_ne (hmax s (Nat.primeFactors_mono hd hn.ne_zero hsw)) ?_
    intro eq
    exact hprime.coprime_iff_not_dvd.mp hco.symm (eq ▸ Nat.dvd_of_mem_primeFactors hsw)
  · rw [← isMultiplicative_sigma.map_mul_of_coprime (hco.pow_right _),mul_assoc,← hfact,he]

-- Reduce the ratio for the remaining part. Its numerator records whether
-- the largest prime power supplies the multiplier.
set_option maxHeartbeats 850000 in
private lemma reduced95 {W p r e : ℕ} (hw : 0<W) (hp : p.Prime) (hpr : p<r)
    (hr : r.Prime) (hco : W.Coprime r)
    (he : sigma 1 W*sigma 1 (r^e)=p*W*r^e) :
    let U := sigma 1 W / Nat.gcd (sigma 1 W) W
    (p ∣ sigma 1 (r^e) ∧ U=r^e) ∨ (¬p ∣ sigma 1 (r^e) ∧ U=p*r^e) := by
  let S := sigma 1 W
  let g := Nat.gcd S W
  intro U
  have hg : 0<g := Nat.gcd_pos_of_pos_right S hw
  have hd : g ∣ W := Nat.gcd_dvd_right S W
  have hs : g*U = S := Nat.mul_div_cancel' (Nat.gcd_dvd_left S W)
  have hred : U*sigma 1 (r^e) = W/g*(p*r^e) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc,← mul_assoc,hs,Nat.mul_div_cancel' hd]
    exact he.trans (by ring)
  have hu : U ∣ p*r^e := (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    (by rw [← hred];exact dvd_mul_right _ _)
  have hrr : r^e ∣ U := by
    apply ((hco.symm.coprime_dvd_right hd).pow_left _).dvd_of_dvd_mul_left
    rw [hs]
    apply ((hr.coprime_iff_not_dvd.mpr (show ¬r∣sigma 1 (r^e) by
      rw [sigma_one_apply_prime_pow hr,geom_sum_succ]
      simp [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_eq_of_lt hr.one_lt])).pow_left _).dvd_of_dvd_mul_right
    rw [he]; exact dvd_mul_left _ _
  by_cases hsp : p ∣ sigma 1 (r^e)
  · obtain ⟨d,hd'⟩ := hsp
    rw [hd',mul_left_comm U, mul_left_comm (W/g)] at hred
    have hx := Nat.eq_of_mul_eq_mul_left hp.pos hred
    exact Or.inl ⟨⟨d,hd'⟩,Nat.dvd_antisymm ((Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
      (by rw [← hx];exact dvd_mul_right _ _)) hrr⟩
  · have hpu : p ∣ U := (hp.dvd_mul.mp (show p ∣ U*sigma 1 (r^e) by
      rw [hred];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)).resolve_right hsp
    have hcop := ((Nat.coprime_primes hp hr).mpr hpr.ne).pow_right e
    exact Or.inr ⟨hsp,Nat.dvd_antisymm hu (hcop.mul_dvd_of_dvd_of_dvd hpu hrr)⟩

-- Adapted from @para1lel's a94/Four.lean and a84 sieve (A386424, #129237),
-- building on @Value-DD, @JeremyDevs and @William7743 (receipt 77330),
-- with the Euler bound from @para1lel #276900. See also @baenregod #125650
-- and @William7743 #2264036 for the missing-prime problem.
-- Adjoin both missing primes to compare with a single list of primes starting at 2.
set_option maxHeartbeats 850000 in
private lemma sieve_count95 {n p q : ℕ} (hn : 1 < n) (hp : p.Prime) (hq : q.Prime)
    (hlt : q < p) (hp0 : ¬p ∣ n) (hq0 : ¬q ∣ n) (he : sigma 1 n = p*n)
    (D k a b : ℕ) (hD : 1 < D) (hab : a*(p-1)*(q-1) ≤ b*p*p*q)
    (hc : let l := (List.range D).filter fun r => decide (Nat.Prime r)
          k+2 ≤ l.length ∧ b*l.prod < a*(l.map (fun r => r-1)).prod) :
    k+1 ≤ n.primeFactors.card := by
  by_contra! hk
  let t := insert p (insert q n.primeFactors)
  have hqn : q ∉ n.primeFactors := fun h => hq0 (Nat.dvd_of_mem_primeFactors h)
  have hpn : p ∉ insert q n.primeFactors := fun h =>
    (mem_insert.mp h).elim hlt.ne' (fun h' => hp0 (Nat.dvd_of_mem_primeFactors h'))
  have ht (r : ℕ) (hr : r ∈ t) : r.Prime := by
    rcases mem_insert.mp hr with rfl | hr
    · exact hp
    rcases mem_insert.mp hr with rfl | hr
    · exact hq
    exact Nat.prime_of_mem_primeFactors hr
  have hbase : p*(∏ r ∈ n.primeFactors, (r-1)) ≤ ∏ r ∈ n.primeFactors, r := by
    have hn0 : 0 < n := by omega
    apply Nat.le_of_mul_le_mul_left _ hn0
    rw [← mul_assoc, mul_comm n p, ← he]
    exact euler91 hn0
  have hbig : a*(∏ r ∈ t, (r-1)) ≤ b*(∏ r ∈ t, r) := by
    unfold t
    rw [prod_insert hpn, prod_insert hqn, prod_insert hpn, prod_insert hqn]
    calc
      _ = a*(p-1)*(q-1)*(∏ r ∈ n.primeFactors, (r-1)) := by simp only [mul_assoc]
      _ ≤ b*p*p*q*(∏ r ∈ n.primeFactors, (r-1)) := Nat.mul_le_mul_right _ hab
      _ = b*p*q*(p*(∏ r ∈ n.primeFactors, (r-1))) := by ac_rfl
      _ ≤ b*p*q*(∏ r ∈ n.primeFactors, r) := Nat.mul_le_mul_left _ hbase
      _ = _ := by simp only [mul_assoc]
  let l := (List.range D).filter fun r => decide (Nat.Prime r)
  let s := l.toFinset
  have hl : l.Nodup := List.nodup_range.filter _
  have hs (r : ℕ) (hr : r ∈ s) : 1 < r ∧ r ≤ D := by
    obtain ⟨hrD,hr'⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
    exact ⟨(of_decide_eq_true hr' : r.Prime).one_lt, (List.mem_range.mp hrD).le⟩
  have hout (r : ℕ) (hr : r ∈ t) (hrs : r ∉ s) : D ≤ r := by
    by_contra! hlt'
    exact hrs (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hlt',
      decide_eq_true (ht r hr)⟩))
  have hdiff : (t \ s).card ≤ (s \ t).card := by
    have hcard : t.card ≤ s.card := by
      unfold t s
      rw [card_insert_of_notMem hpn, card_insert_of_notMem hqn, List.toFinset_card_of_nodup hl]
      exact (Nat.add_le_add_right (Nat.le_of_lt_succ hk) 2).trans hc.1
    have h₁ := card_sdiff_add_card_inter t s
    have h₂ := card_sdiff_add_card_inter s t
    rw [inter_comm] at h₂
    omega
  let w := fun r : ℕ => (r : ℚ) / (r-1 : ℕ)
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
  have hnn (r : ℕ) : 0 ≤ w r := by unfold w; positivity
  have hprod : (∏ r ∈ t, w r) ≤ ∏ r ∈ s, w r := by
    rw [← prod_inter_mul_prod_sdiff t s, ← prod_inter_mul_prod_sdiff s t, inter_comm s t]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun r _ => hnn r)
    calc
      _ ≤ ∏ _r ∈ t \ s, w D := prod_le_prod (fun r _ => hnn r) fun r hr =>
        mono hD (hout r (mem_sdiff.mp hr).1 (mem_sdiff.mp hr).2)
      _ ≤ ∏ _r ∈ s \ t, w D := by
        simpa only [prod_const] using pow_le_pow_right₀ hw hdiff
      _ ≤ _ := prod_le_prod (fun _ _ => hnn _) fun r hr =>
        (hs r (mem_sdiff.mp hr).1).elim fun h k' => mono h k'
  have ht0 : 0 < ∏ r ∈ t, (r-1) := prod_pos fun r hr => Nat.sub_pos_of_lt (ht r hr).one_lt
  have hs0 : 0 < ∏ r ∈ s, (r-1) := prod_pos fun r hr => Nat.sub_pos_of_lt (hs r hr).1
  have hlarge : (a:ℚ) ≤ b * (∏ r ∈ t, w r) := by
    unfold w
    rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← mul_div_assoc,
      le_div_iff₀ (by exact_mod_cast ht0)]
    exact_mod_cast hbig
  have hsmall : (b:ℚ) * (∏ r ∈ s, w r) < a := by
    unfold w
    rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← mul_div_assoc,
      div_lt_iff₀ (by exact_mod_cast hs0), show s = l.toFinset from rfl,
      List.prod_toFinset _ hl, List.prod_toFinset _ hl, List.map_id']
    exact_mod_cast hc.2
  exact hsmall.not_ge (hlarge.trans (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)))

-- The augmented product is at least 9, 75/8 or 245/24, respectively.
-- The first 34, 40 or 60 primes give strictly smaller products.
set_option maxRecDepth 3000 in
set_option maxHeartbeats 850000 in
private lemma sieve95 {n p q : ℕ} (hn : 1<n) (hp : p.Prime) (hq : q.Prime) (hlt : q<p)
    (hp0 : ¬p∣n) (hq0 : ¬q∣n) (he : sigma 1 n=p*n) :
    33≤n.primeFactors.card ∧ (5≤p → 39≤n.primeFactors.card) ∧
      (7≤p → 59≤n.primeFactors.card) := by
  have small (r : ℕ) (hr : r.Prime) : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ 11 ≤ r := by
    by_cases h : 11 ≤ r
    · omega
    have := hr.two_le
    interval_cases r <;> first | decide | exact absurd hr (by decide)
  have hp' := small p hp
  have hq' := small q hq
  have trial := sieve_count95 hn hp hq hlt hp0 hq0 he
  by_cases hp3 : p = 3
  · subst p
    have h := trial 140 32 9 1 (by decide) (by omega) (by decide +kernel)
    omega
  by_cases hp5 : p = 5
  · subst p
    have h := trial 174 38 75 8 (by decide) (by omega) (by decide +kernel)
    omega
  have hab : 245*(p-1)*(q-1) ≤ 24*p*p*q := by
    by_cases h : 11 ≤ p
    · exact Nat.mul_le_mul (Nat.mul_le_mul (by omega : 245 ≤ 24*p) (Nat.sub_le p 1))
        (Nat.sub_le q 1)
    have hp7 : p = 7 := by omega
    subst p
    omega
  have h := trial 282 58 245 24 (by decide) hab (by decide +kernel)
  omega

-- Prior sources for H3: @baenregod's reduction #125650 and @William7743 #2264036.
set_option maxHeartbeats 850000 in
private lemma sigmaProduct95 {n : ℕ} (hn : 1 < n) :
    sigma 1 n = ∏ s ∈ n.primeFactors, sigma 1 (s ^ n.factorization s) := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ (by omega : n ≠ 0)]
  exact prod_congr n.support_factorization fun _ _ => rfl

set_option maxHeartbeats 850000 in
private lemma missingOrder95 {n p q : ℕ} (hn : 1 < n) (hp : p.Prime) (hq : q.Prime)
    (hlt : q < p) (hq0 : ¬ q ∣ n) (he : sigma 1 n = p * n) :
    ∀ s ∈ n.primeFactors, (s % q = 1 → ¬ q ∣ n.factorization s + 1) ∧
      (s % q ≠ 1 → ¬ orderOf (s : ZMod q) ∣ n.factorization s + 1) := by
  let : Fact q.Prime := ⟨hq⟩
  have habsent : ¬ q ∣ sigma 1 n := by
    rw [he, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq hp]
    exact not_or_intro hlt.ne hq0
  rw [sigmaProduct95 hn] at habsent
  intro s hs
  have hblock : ¬ q ∣ sigma 1 (s ^ n.factorization s) := fun hd =>
    habsent (hd.trans (dvd_prod_of_mem (fun r => sigma 1 (r ^ n.factorization r)) hs))
  rw [← ZMod.natCast_eq_zero_iff, sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hs)] at hblock
  push_cast at hblock
  have hone : (s : ZMod q) = 1 ↔ s % q = 1 := by
    simpa only [Nat.cast_one, Nat.mod_eq_of_lt hq.one_lt] using ZMod.natCast_eq_natCast_iff' s 1 q
  constructor
  · intro h hd
    apply hblock
    rw [hone.mpr h]
    simpa only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] using
      (ZMod.natCast_eq_zero_iff _ q).mpr hd
  · intro h hd
    have hzero := geom_sum_mul (s : ZMod q) (n.factorization s + 1)
    rw [orderOf_dvd_iff_pow_eq_one.mp hd, sub_self] at hzero
    exact h (hone.mp (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hblock)))

set_option maxHeartbeats 850000 in
private lemma missing95 {n p q : ℕ} (hn : 1 < n) (hp : p.Prime) (hq : q.Prime)
    (hlt : q < p) (hq0 : ¬ q ∣ n) (he : sigma 1 n = p * n) :
    ∀ s ∈ n.primeFactors, (s % q = 1 → ¬ q ∣ n.factorization s + 1) ∧
      (s % q ≠ 1 → ¬ (q - 1) ∣ n.factorization s + 1) := by
  let : Fact q.Prime := ⟨hq⟩
  intro s hs
  obtain ⟨h₁, h₂⟩ := missingOrder95 hn hp hq hlt hq0 he s hs
  have hs0 : (s : ZMod q) ≠ 0 := fun h =>
    hq0 (((ZMod.natCast_eq_zero_iff s q).mp h).trans (Nat.dvd_of_mem_primeFactors hs))
  exact ⟨h₁, fun h hd => h₂ h ((ZMod.orderOf_dvd_card_sub_one hs0).trans hd)⟩

set_option maxHeartbeats 850000 in
private lemma source95 {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hp0 : ¬ p ∣ n)
    (he : sigma 1 n = p * n) :
    ∃! s : ℕ, s ∈ n.primeFactors ∧ p ∣ sigma 1 (s ^ n.factorization s) := by
  let f := fun s : ℕ => sigma 1 (s ^ n.factorization s)
  have hprod : ∏ s ∈ n.primeFactors, f s = p * n := (sigmaProduct95 hn).symm.trans he
  have hd : p ∣ ∏ s ∈ n.primeFactors, f s := hprod.symm ▸ dvd_mul_right p n
  obtain ⟨s, hs, hps⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff f).mp hd
  refine ⟨s, ⟨hs, hps⟩, ?_⟩
  rintro t ⟨ht, hpt⟩
  by_contra hne
  have hd' : p ∣ ∏ r ∈ n.primeFactors.erase s, f r :=
    hpt.trans (dvd_prod_of_mem f (mem_erase.mpr ⟨hne, ht⟩))
  apply hp0
  apply (mul_dvd_mul_iff_left hp.ne_zero).mp
  rw [← hprod, ← prod_erase_mul _ f hs]
  exact mul_dvd_mul hd' hps

def H1 : Prop :=
  ∀ W : ℕ, 0<W →
    let S := sigma 1 W
    let p := S/W+1
    let U := S / Nat.gcd S W
    let D := p*W-S
    let r := (p*W-1)/D
    let H := p*W-D*r
    let e := Nat.log r (S/H)
    let n := W*r^e
    let j := n.primeFactors.card
    let A := ((j+2)*j+2)^(2^(j*2))
    p.Prime → r.Prime → 3 ≤ p → p<r → W.Coprime r → (∀ s ∈ W.primeFactors, s<r) →
    0 < D → 0 < H → H ≤ D → 0<e → H*r^e=S → H*sigma 1 (r^e)=p*W →
    U=r^e → p ∣ sigma 1 (r^e) →
    33≤j → (5≤p → 39≤j) → (7≤p → 59≤j) →
    2^n.factorization 2 ≤ A → n ≤ A*((j+2)*A*j+1)^(2^(j*2)) →
    (∃! s : ℕ, s ∈ n.primeFactors ∧ p ∣ sigma 1 (s ^ n.factorization s)) →
    ¬p ∣ n →
    (∃ q ∈ Icc 2 (p-1), q.Prime ∧ ¬q ∣ n ∧
      ∀ s ∈ n.primeFactors, (s % q = 1 → ¬ q ∣ n.factorization s + 1) ∧
        (s % q ≠ 1 → ¬ orderOf (s : ZMod q) ∣ n.factorization s + 1)) → False

def H2 : Prop :=
  ∀ W : ℕ, 0<W →
    let S := sigma 1 W
    let p := S/W+1
    let U := S / Nat.gcd S W
    let D := p*W-S
    let r := (p*W-1)/D
    let H := p*W-D*r
    let e := Nat.log r (S/H)
    let n := W*r^e
    let j := n.primeFactors.card
    let A := ((j+2)*j+2)^(2^(j*2))
    p.Prime → r.Prime → 3 ≤ p → p<r → W.Coprime r → (∀ s ∈ W.primeFactors, s<r) →
    0 < D → 0 < H → H ≤ D → 0<e → H*r^e=S → H*sigma 1 (r^e)=p*W →
    U=p*r^e → (¬p ∣ sigma 1 (r^e)) →
    33≤j → (5≤p → 39≤j) → (7≤p → 59≤j) →
    2^n.factorization 2 ≤ A → n ≤ A*((j+2)*A*j+1)^(2^(j*2)) →
    (∃! s : ℕ, s ∈ n.primeFactors ∧ p ∣ sigma 1 (s ^ n.factorization s)) →
    ¬p ∣ n →
    (∃ q ∈ Icc 2 (p-1), q.Prime ∧ ¬q ∣ n ∧
      ∀ s ∈ n.primeFactors, (s % q = 1 → ¬ q ∣ n.factorization s + 1) ∧
        (s % q ≠ 1 → ¬ orderOf (s : ZMod q) ∣ n.factorization s + 1)) → False


set_option maxHeartbeats 2100000 in
theorem main : H1 → H2 → OMA.R_oeis_a323653_R1.H3 := by
  intro h1 h2 n p hn hp hp0 he q hq hlt
  change sigma 1 n = p*n at he
  by_contra hq0
  have hp3 : 3 ≤ p := by have := hq.two_le; omega
  obtain ⟨W,r,e,hw,hr,hpr,he0,hco,rfl,hmax,heq⟩ := largest95 hn hp0 he
  obtain ⟨hd,hp',hr',hh,hhd,hs,he',hprod⟩ := exact_block (sigma_pos_iff.mpr hw) hw hp3 hr hpr.le he0 heq
  obtain ⟨hj,hj5,hj7⟩ := sieve95 hn hp hq hlt hp0 hq0 he
  obtain ⟨ht,hcap⟩ := height95 hn hp hp0 he
  have hsrc := source95 hn hp hp0 he
  have hord := missingOrder95 hn hp hq hlt hq0 he
  have hmem := mem_Icc.mpr (show 2≤q ∧ q≤p-1 from ⟨hq.two_le,by omega⟩)
  rcases reduced95 hw hp hpr hr hco heq with ⟨hsp,hu⟩ | ⟨hsp,hu⟩
  · specialize h1 W hw
    dsimp only at h1
    rw [← hp',←hr',←he'] at h1
    exact h1 hp hr hp3 hpr hco hmax hd hh hhd he0 hs hprod hu hsp hj hj5 hj7 ht hcap hsrc hp0
      ⟨q,hmem,hq,hq0,hord⟩
  · specialize h2 W hw
    dsimp only at h2
    rw [← hp',←hr',←he'] at h2
    exact h2 hp hr hp3 hpr hco hmax hd hh hhd he0 hs hprod hu hsp hj hj5 hj7 ht hcap hsrc hp0
      ⟨q,hmem,hq,hq0,hord⟩

end OMA.R_oeis_a323653_R1_H3_R1

