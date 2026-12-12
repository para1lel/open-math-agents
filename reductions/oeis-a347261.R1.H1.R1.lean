import OMAReductions.R_oeis_a347261_R1

/-!
# A347261, a second factor of eleven

Credit to Timothy L. Tiffin (OEIS A347261), Sudharsan Rajendiran,
@baenregod (#134952), and @joce (desk #1008935) for the initial
prime-power approach. Adapted from @para1lel #276664 and #276555,
including @dk8827's cyclotomic argument via LTS Wiki 19566.

Write n = 2^a h t². Keep the full 3-part and all other odd prime powers
of exponent different from two in h. The lengths at the odd exponents
in h determine a exactly. Set C = 11(2^(a+1)−1)σ(h) and N = 2^(a+5)h.
If 3 divides n, abundance at 121 and factors forced by the dyadic block
imply a ≤ 1. The reduced numerator of Cσ(x²)/N gives t by iteration.
Without a factor of 3, every omitted prime is 2 modulo 3, so t² is
exactly C/gcd(C,N). A support bound makes both tests finite for fixed
a and fixed number of distinct odd prime factors. Exclusion over all h
in these two tests remains open.
-/

namespace OMA.R_oeis_a347261_R1_H1_R1
open Finset ArithmeticFunction

/- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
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
set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
private lemma rational_force {a b x y k U K D : ℕ} (ha : 0 < a) (ho : Odd a) (hD : 0 < D) (he : D*b=K*a)
    (hK : 0<K) (hy : 0 < y) (hd : y ∣ a*b) (hden : (K*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hb : 0<b := Nat.pos_of_dvd_of_pos (show b ∣ K*a from he ▸ dvd_mul_left b D) (Nat.mul_pos hK ha)
  have hex : (a:ℚ)/b = (D:ℚ)/K := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm]
    exact_mod_cast he.symm
  rw [hex] at hgap
  have hs : |(K:ℚ)*x-D*y| < 1 := by
    rw [show (K:ℚ)*x-D*y=((x:ℚ)/y-(D:ℚ)/K)*(K*y) by field_simp,abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<K*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(K*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : K*x < D*y+1 := by exact_mod_cast (show (K:ℚ)*x<D*y+1 by linarith)
  have h₂ : D*y < K*x+1 := by exact_mod_cast (show (D:ℚ)*y<K*x+1 by linarith)
  have hxy : D*y=K*x := by omega
  have hx : Odd x := by
    have hd' := Nat.mul_dvd_mul_left D hd
    rw [hxy,mul_left_comm D,he,mul_left_comm a] at hd'
    exact (ho.mul ho).of_dvd_nat ((Nat.mul_dvd_mul_iff_left hK).mp hd')
  have hmatch : a*y=x*b := by
    apply Nat.eq_of_mul_eq_mul_left hD
    rw [mul_left_comm D a,hxy,mul_left_comm D x,he];ring
  exact (hord hx).2 hmatch ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < K*k+1)).trans hden

set_option maxHeartbeats 750000 in
private lemma rational_bound {m K D : ℕ} (hm : Odd m) (hK : 0 < K) (hD : 0 < D) (he : D*sigma 1 m=K*m) :
    sigma 1 m ≤ (K*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (K*m.primeFactors.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product hm.pos hm
    (lt_of_lt_of_le (by positivity) hU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  apply le_trans _ hmax
  refine rational_force hm.pos hm hD he hK hy hdy ?_ hg hord
  apply le_trans _ hprod
  exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/DescartesNumber.descartes_cubeFree_not_dvd_three_primeFactors_gt_million.lean#L30-L53 (via LTS Wiki)
private theorem cyclotomic_prime_mod_three {p q : ℕ} (hq : q.Prime)
    (h : q ∣ p ^ 2 + p + 1) : q = 3 ∨ q % 3 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ^ 2 + p + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr h
  by_cases h1 : (p : ZMod q) = 1
  · left
    have hz3 : (3 : ZMod q) = 0 := by norm_num [h1] at hz ⊢; exact hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz3)
    exact (Nat.prime_three.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
  · right
    have hpow : (p : ZMod q) ^ 3 = 1 := by
      linear_combination ((p : ZMod q) - 1) * hz
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz0
      simp [hz0] at hz
    have ho := orderOf_dvd_of_pow_eq_one hpow
    have ho3 := (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left
      (orderOf_eq_one_iff.not.mpr h1)
    have hd := ZMod.orderOf_dvd_card_sub_one hp0
    rw [ho3] at hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hq2 := hq.two_le
    omega


set_option maxHeartbeats 750000 in
private lemma phi_product (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    sigma 1 ((∏ q ∈ S, q)^2) = ∏ q ∈ S, (q^2+q+1) := by
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (hs q hq)]
    simp [Finset.sum_range_succ]; ring
  · intro p hp q hq hpq
    exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow_left 2).pow_right 2


set_option maxHeartbeats 750000 in
private lemma terminal {s : ℕ} (hs : Squarefree s) (h3 : ¬3 ∣ s)
    (hd : s^2 ∣ sigma 1 (s^2)) : s = 1 := by
  have hprod : sigma 1 (s^2) = ∏ p ∈ s.primeFactors, (p^2+p+1) := by
    have h := phi_product s.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rwa [Nat.prod_primeFactors_of_squarefree hs] at h
  rw [hprod] at hd
  have h1 (p) (hp : p ∈ s.primeFactors) : p%3=1 := by
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hn := mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (not_not.mpr ((dvd_pow hpd two_ne_zero).trans hd))
    rw [Nat.coprime_prod_right_iff] at hn
    push Not at hn
    obtain ⟨q,_,hq⟩ := hn
    exact (cyclotomic_prime_mod_three (Nat.prime_of_mem_primeFactors hp)
      (not_not.mp (mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr hq))).resolve_left
        (fun he => h3 (he ▸ hpd))
  have hv : 3^s.primeFactors.card ∣ ∏ p ∈ s.primeFactors, (p^2+p+1) := by
    rw [← Finset.prod_const]
    refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod,h1 p hp]
  have hle := (((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left _).pow_right 2).mul_dvd_of_dvd_of_dvd hv hd
  by_contra hn
  have hne := Nat.nonempty_primeFactors.mpr (show 1<s by have := hs.ne_zero;omega)
  have hlt : ∏ p ∈ s.primeFactors, (p^2+p+1) < ∏ p ∈ s.primeFactors, 3*p^2 := by
    refine prod_lt_prod_of_nonempty (fun _ _ => by positivity) (fun p hp => ?_) hne
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    nlinarith
  rw [prod_mul_distrib,prod_const,prod_pow,Nat.prod_primeFactors_of_squarefree hs] at hlt
  exact hlt.not_ge (Nat.le_of_dvd (prod_pos fun _ _ => by positivity) hle)

-- Prime splitting argument of @para1lel (#270161, #269578) and @dk8827 (LTS Wiki #19566).
set_option maxHeartbeats 750000 in
private lemma tail_budget {t C N : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t) (hc : 0 < C)
    (hn : 0 < N) (h : C * sigma 1 (t^2) = N * t^2) (hct : t.Coprime N) :
    t.primeFactors.card ≤ (C / Nat.gcd C N).primeFactors.card + (N.factorization 3 - C.factorization 3) := by
  have hphi := phi_product t.primeFactors (fun _ hq => (Nat.mem_primeFactors.mp hq).1)
  rw [Nat.prod_primeFactors_of_squarefree hs] at hphi
  rw [hphi] at h
  let A := t.primeFactors.filter (fun q => q % 3 = 1)
  let B := t.primeFactors.filter (fun q => ¬q % 3 = 1)
  have hB : B ⊆ (C / Nat.gcd C N).primeFactors := by
    intro q hq
    obtain ⟨hmem, hres⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
    have hcop : q.Coprime (∏ r ∈ t.primeFactors, (r^2+r+1)) := by
      refine Nat.coprime_prod_right_iff.mpr fun r _ => hp.coprime_iff_not_dvd.mpr fun hr => ?_
      rcases cyclotomic_prime_mod_three hp hr with he | he
      · exact h3 (he ▸ hd)
      · exact hres he
    have hg := Nat.gcd_dvd_left C N
    have hcg : C = Nat.gcd C N * (C / Nat.gcd C N) := (Nat.mul_div_cancel' hg).symm
    have hq : q ∣ C := by
      apply hcop.dvd_of_dvd_mul_right
      rw [h, sq]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd t) N
    rw [hcg] at hq
    have hcq := (hct.of_dvd_left hd).of_dvd_right (Nat.gcd_dvd_right C N)
    exact Nat.mem_primeFactors.mpr ⟨hp,hcq.dvd_of_dvd_mul_left hq,
      fun hz => hc.ne' (by rwa [hz,mul_zero] at hcg)⟩
  have hA : 3^A.card ∣ ∏ q ∈ A, (q^2+q+1) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    have hres := (Finset.mem_filter.mp hq).2
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (q^2), Nat.pow_mod, hres]
  have hpow : 3^(C.factorization 3 + A.card) ∣ N * t^2 := by
    rw [← h,pow_add]
    exact Nat.mul_dvd_mul (Nat.ordProj_dvd _ _) (hA.trans (Finset.prod_dvd_prod_of_subset A t.primeFactors
      (fun q => q^2+q+1) (Finset.filter_subset _ _)))
  have hcop := ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_right 2).pow_left (C.factorization 3 + A.card)
  have hval := (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp
    (hcop.dvd_of_dvd_mul_right hpow)
  rw [← Finset.card_filter_add_card_filter_not (fun q => q % 3 = 1), Nat.add_comm]
  exact Nat.add_le_add (Finset.card_le_card hB) (show A.card ≤ N.factorization 3 - C.factorization 3 by omega)

-- Based on @para1lel (#270161, #269578) and @dk8827 (via LTS Wiki #19566).
set_option maxHeartbeats 750000 in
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

/- Iterating the radical of the reduced numerator recovers the squarefree tail. -/
set_option maxHeartbeats 750000 in
private lemma recover_tail {t C N a : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t) (hn : 0 < N)
    (h : C*sigma 1 (t^2) = N*t^2) (hk : t.primeFactors.card ≤ (C / Nat.gcd C N).primeFactors.card + a) :
    (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[a+1] 1 = t := by
  let g := fun x : ℕ => (C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N
  let f := fun x : ℕ => ∏ p ∈ (g x).primeFactors, p
  have hgt : g t = t^2 := by
    unfold g
    rw [h, Nat.gcd_comm, Nat.gcd_mul_right_right, Nat.mul_div_cancel_left _ hn]
  have hft : f t = t := by
    unfold f
    rw [hgt, Nat.primeFactors_pow t (by decide : 2 ≠ 0), Nat.prod_primeFactors_of_squarefree hs]
  have hsplit (x s : ℕ) (hxs : Squarefree (x*s)) :
      sigma 1 ((x*s)^2) = sigma 1 (x^2)*sigma 1 (s^2) := by
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
      (((Nat.coprime_of_squarefree_mul hxs).pow_left 2).pow_right 2)]
  have gmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : g x ∣ g y := by
    have sy := hs.squarefree_of_dvd dy
    obtain ⟨z,rfl⟩ := d
    have hh : C*sigma 1 (x^2) ∣ C*sigma 1 ((x*z)^2) := by
      rw [hsplit x z sy]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
    exact (strip_divides hn).mpr (hh.trans ((strip_divides hn).mp (dvd_refl _)))
  have gdvd (x : ℕ) (dx : x ∣ t) : g x ∣ t^2 :=
    (gmono x t dx (dvd_refl t)).trans (dvd_of_eq hgt)
  have gnz (x : ℕ) (dx : x ∣ t) : g x ≠ 0 :=
    ne_zero_of_dvd_ne_zero (pow_ne_zero 2 hs.ne_zero) (gdvd x dx)
  have hmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : f x ∣ f y :=
    Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
      (Nat.primeFactors_mono (gmono x y d dy) (gnz y dy))
  have fixed (x : ℕ) (dx : x ∣ t) (e : f x = x) : x = t := by
    obtain ⟨s,he⟩ := (show ∃ s, t = x*s from dx)
    have hsf : Squarefree (x*s) := he ▸ hs
    have hcop : (g x).Coprime s := by
      refine Nat.coprime_of_dvd' fun p hp hpg hps => ?_
      have hpx : p ∣ x := by
        have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpg,gnz x dx⟩
        exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem).trans (dvd_of_eq e)
      simpa only [(Nat.coprime_of_squarefree_mul hsf).gcd_eq_one] using Nat.dvd_gcd hpx hps
    have hd : C*sigma 1 (x^2) ∣ N*x^2 := by
      apply (strip_divides hn).mp
      apply (hcop.pow_right 2).dvd_of_dvd_mul_right
      rw [← mul_pow, ← he]
      exact gdvd x dx
    have hdiv : s^2 ∣ sigma 1 (s^2) := by
      apply Nat.dvd_of_mul_dvd_mul_left (mul_pos hn (pow_pos (Nat.pos_of_ne_zero hsf.of_mul_left.ne_zero) 2))
      rw [he, hsplit x s hsf, mul_pow, ← mul_assoc, ← mul_assoc] at h
      rw [← h]
      exact Nat.mul_dvd_mul hd (dvd_refl _)
    have hst : s ∣ t := by rw [he]; exact dvd_mul_left _ _
    rw [he, terminal hsf.of_mul_right (fun d => h3 (d.trans hst)) hdiv, mul_one]
  have iter (n : ℕ) : f^[n+1] 1 ∣ t ∧ f^[n+1] 1 ∣ f (f^[n+1] 1) ∧
      (f^[n+1] 1 = t ∨ (C / Nat.gcd C N).primeFactors.card + n ≤ (f^[n+1] 1).primeFactors.card) := by
    induction n with
    | zero =>
      have ht := (hmono 1 t (one_dvd _) (dvd_refl t)).trans (dvd_of_eq hft)
      refine ⟨ht,hmono 1 (f 1) (one_dvd _) ht,Or.inr ?_⟩
      rw [Nat.add_zero]
      apply card_le_card
      change (C / Nat.gcd C N).primeFactors ⊆ (f 1).primeFactors
      have h1 : g 1 = C / Nat.gcd C N := by simp [g]
      rw [← h1]
      exact fun p hp => Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_prod_of_mem (fun q : ℕ => q) hp, (hs.squarefree_of_dvd ht).ne_zero⟩
    | succ n ih =>
      obtain ⟨dx,df,ih⟩ := ih
      let x := f^[n+1] 1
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
      rw [← Nat.add_assoc]
      apply lt_of_le_of_lt he
      apply Finset.card_lt_card
      refine ⟨Nat.primeFactors_mono df sy.ne_zero,fun hsub => eq ?_⟩
      exact (Nat.prod_primeFactors_of_squarefree sy).symm.trans
        ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) (Finset.Subset.antisymm hsub
          (Nat.primeFactors_mono df sy.ne_zero))).trans (Nat.prod_primeFactors_of_squarefree sx))
  obtain ⟨dx,_,he⟩ := iter a
  rcases he with he|he
  · exact he
  have hx := hs.squarefree_of_dvd dx
  have eq := Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono dx hs.ne_zero) (hk.trans he)
  exact (Nat.prod_primeFactors_of_squarefree hx).symm.trans
    ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) eq).trans (Nat.prod_primeFactors_of_squarefree hs))

-- Adapted from @para1lel #276259. Extract exactly the primes other than 3 of exponent two.
set_option maxHeartbeats 750000 in
private lemma shape87 {m : ℕ} (hm : 0 < m) :
    ∃ h t : ℕ, 0 < h ∧ Squarefree t ∧ ¬3 ∣ t ∧ h.Coprime t ∧ m = h*t^2 ∧
      ∀ p ∈ h.primeFactors, p = 3 ∨ h.factorization p ≠ 2 := by
  let S := m.primeFactors.filter fun p => p ≠ 3 ∧ m.factorization p = 2
  have hd : (∏ p ∈ S, p)^2 ∣ m := by
    calc
      _ = ∏ p ∈ S, p ^ m.factorization p := by
        rw [← Finset.prod_pow]
        exact prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2]
      _ ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        prod_dvd_prod_of_subset S m.primeFactors (fun p => p ^ m.factorization p) (filter_subset _ _)
      _ = m := Nat.prod_factorization_pow_eq_self hm.ne'
  have ht := Nat.pos_of_dvd_of_pos hd hm
  obtain ⟨h,he⟩ := hd
  have hdm : h ∣ m := ⟨_, he.trans (mul_comm _ _)⟩
  have hh := Nat.pos_of_dvd_of_pos hdm hm
  have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hco : h.Coprime (∏ p ∈ S, p) := by
    refine Nat.Coprime.prod_right fun p hps => ?_
    apply Nat.Coprime.symm
    apply (hp p hps).coprime_iff_not_dvd.mpr
    intro hph
    have h3 : p^3 ∣ m := by
      rw [pow_succ, he]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_prod_of_mem (fun q => q) hps) 2) hph
    have hle := ((hp p hps).pow_dvd_iff_le_factorization hm.ne').mp h3
    rw [(mem_filter.mp hps).2.2] at hle
    exact (by decide : ¬ 3 ≤ (2 : ℕ)) hle
  refine ⟨h,_,hh,?_,?_,hco,he.trans (mul_comm _ _),?_⟩
  · exact squarefree_prod_of_pairwise_isCoprime (fun p u q v hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p u) (hp q v)).mpr hne))
      (fun p u => (hp p u).squarefree)
  · rw [← Nat.prime_three.coprime_iff_not_dvd,Nat.coprime_prod_right_iff]
    exact fun p u => (Nat.coprime_primes Nat.prime_three (hp p u)).mpr (mem_filter.mp u).2.1.symm
  intro p ph
  obtain ⟨hpr,hph,_⟩ := Nat.mem_primeFactors.mp ph
  have hpt := hco.of_dvd_left hph
  refine or_iff_not_imp_left.mpr fun hne hf => ?_
  have hfm : m.factorization p = 2 := by
    rw [he, Nat.factorization_mul ht.ne' hh.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hpr.coprime_iff_not_dvd.mp (hpt.pow_right 2)),
      zero_add, hf]
  have hps : p ∈ S := mem_filter.mpr ⟨hpr.mem_primeFactors (hph.trans hdm) hm.ne',hne,hfm⟩
  exact hpr.coprime_iff_not_dvd.mp hpt (dvd_prod_of_mem (fun q => q) hps)


-- For the reduction of @baenregod (#134952), measure the 2-part of each prime-power sum.
set_option maxHeartbeats 750000 in
private lemma sigma_v2_87 {p e : ℕ} (hp : p.Prime) (ho : Odd p) :
    (sigma 1 (p ^ e)).factorization 2 =
      if Odd e then (p + 1).factorization 2 + (e + 1).factorization 2 - 1 else 0 := by
  split_ifs with he
  · have hg : sigma 1 (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
      rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_lt.le]
    have ht := padicValNat.pow_two_sub_one hp.one_lt ho.not_two_dvd_nat (Nat.add_one_ne_zero e)
      (he.add_odd odd_one)
    rw [← hg, padicValNat.mul (sigma_pos 1 _ (pow_ne_zero e hp.ne_zero)).ne'
      (Nat.sub_ne_zero_of_lt hp.one_lt)] at ht
    simp only [Nat.factorization_def _ Nat.prime_two]
    omega
  · have hs : Odd (sigma 1 (p ^ e)) := by
      rw [sigma_one_apply_prime_pow hp, odd_sum_iff_odd_card_odd,
        filter_true_of_mem (fun _ _ => ho.pow), card_range]
      exact Nat.odd_add_one.mpr he
    exact Nat.factorization_eq_zero_of_not_dvd hs.not_two_dvd_nat

set_option maxHeartbeats 750000 in
private lemma odd_budget87 {m D a w : ℕ} (ho : Odd m) (hd : Odd D) (hw : Odd w)
    (he : D * sigma 1 m = 2 ^ a * w) :
    (∑ p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)),
      ((p + 1).factorization 2 + (m.factorization p + 1).factorization 2 - 1)) = a := by
  have hv : (sigma 1 m).factorization 2 = a := by
    have h := congrArg (fun x : ℕ => x.factorization 2) he
    rw [Nat.factorization_mul hd.pos.ne' (sigma_pos 1 m ho.pos.ne').ne',
      Nat.factorization_mul (pow_ne_zero a (by decide : (2 : ℕ) ≠ 0)) hw.pos.ne',
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hw.not_two_dvd_nat,
      Nat.factorization_eq_zero_of_not_dvd hd.not_two_dvd_nat, zero_add, add_zero] at h
    exact h
  have hprod : sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) :=
    IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma ho.pos.ne'
  rw [← hv, hprod, Nat.factorization_prod_apply, sum_filter]
  · refine sum_congr rfl (fun p hp => ?_)
    exact (sigma_v2_87 (Nat.prime_of_mem_primeFactors hp)
      (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))).symm
  · intro p hp
    exact (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'

set_option maxHeartbeats 750000 in
private lemma odd_count87 {m D a w : ℕ} (ho : Odd m) (hd : Odd D) (hw : Odd w)
    (he : D * sigma 1 m = 2 ^ a * w) :
    (m.primeFactors.filter (fun p => Odd (m.factorization p))).card ≤ a := by
  rw [← odd_budget87 ho hd hw he, card_eq_sum_ones]
  refine sum_le_sum (fun p hp => ?_)
  obtain ⟨hp, he'⟩ := mem_filter.mp hp
  have hpo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have h₁ := Nat.prime_two.factorization_pos_of_dvd (Nat.add_one_ne_zero p)
    (hpo.add_odd odd_one).two_dvd
  have h₂ := Nat.prime_two.factorization_pos_of_dvd (Nat.add_one_ne_zero (m.factorization p))
    (he'.add_odd odd_one).two_dvd
  omega

-- Dyadic removal as in @para1lel #273215. The 11-adic split in @joce's
-- note #1008935 motivates keeping the full ratio on the odd part instead.
set_option maxHeartbeats 750000 in
private lemma extract88 {n : ℕ} (hn : 0<n) (he : 11*sigma 1 n=32*n) :
    ∃ m : ℕ, Odd m ∧ 2^n.factorization 2*m=n ∧
      11*(2^(n.factorization 2+1)-1)*sigma 1 m=2^(n.factorization 2+5)*m := by
  let a := n.factorization 2
  let m := n / 2^a
  have hm := Nat.coprime_ordCompl Nat.prime_two hn.ne'
  have hsplit : 2^a*m=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hM : sigma 1 (2^a)+1=2^(a+1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa using geom_sum_mul_add (1 : ℕ) (a+1)
  refine ⟨m,Nat.coprime_two_left.mp hm,hsplit,?_⟩
  change 11*(2^(a+1)-1)*sigma 1 m=2^(a+5)*m
  change Nat.Coprime 2 m at hm
  rw [← hM,Nat.add_sub_cancel,mul_assoc,← isMultiplicative_sigma.map_mul_of_coprime
    (hm.pow_left a),hsplit,he,pow_add,mul_comm (2^a),mul_assoc,hsplit]
  rfl

set_option maxHeartbeats 750000 in
private lemma get88 {m a : ℕ} (ho : Odd m)
    (he : 11*(2^(a+1)-1)*sigma 1 m=2^(a+5)*m) :
    ∃ h : ℕ, 0<h ∧ Odd h ∧ (∀ p ∈ h.primeFactors, p=3 ∨ h.factorization p≠2) ∧
    let S := h.primeFactors.filter (fun p => Odd (h.factorization p))
    let v := ∑ p ∈ S, ((p+1).factorization 2+(h.factorization p+1).factorization 2-1)
    let C := 11*(2^(a+1)-1)*sigma 1 h
    let N := 2^(a+5)*h
    ∃ t : ℕ, v=a+5 ∧ m=h*t^2 ∧ Squarefree t ∧ ¬3 ∣ t ∧ h.Coprime t ∧
    C*sigma 1 (t^2)=N*t^2 ∧
    (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[N.factorization 3-C.factorization 3+1] 1=t ∧
    sigma 1 m ≤ (2^(a+5)*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  let D := 11*(2^(a+1)-1)
  have hd : Odd D := (show Odd 11 by decide).mul (by
    have : 0 < 2^a := by positivity
    rw [pow_succ,Nat.odd_iff];omega)
  obtain ⟨h,t,hh,ht,h3t,hct,rfl,hcore⟩ := shape87 ho.pos
  have hho := ho.of_dvd_nat (dvd_mul_right h (t^2))
  have hto := ho.of_dvd_nat (show t ∣ h*t^2 from dvd_mul_of_dvd_right (dvd_pow_self _ two_ne_zero) _)
  let C := D*sigma 1 h
  let N := 2^(a+5)*h
  have hn : 0<N := by unfold N;positivity
  have hc : 0<C := Nat.mul_pos hd.pos (sigma_pos 1 h hh.ne')
  have hb : C*sigma 1 (t^2)=N*t^2 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hct.pow_right 2),← mul_assoc,← mul_assoc] at he
    exact he
  have htN : t.Coprime N := ((Nat.coprime_two_left.mpr hto).symm.pow_right _).mul_right hct.symm
  have hrec := recover_tail ht h3t hn hb (tail_budget ht h3t hc hn hb htN)
  have htodd : Odd (sigma 1 (t^2)) := by
    have hphi := phi_product t.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rw [Nat.prod_primeFactors_of_squarefree ht] at hphi
    rw [hphi,← Nat.coprime_two_left,Nat.coprime_prod_right_iff]
    intro p hp
    have hpodd := hto.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact Nat.coprime_two_left.mpr (((show Odd (p^2) from hpodd.pow).add_odd hpodd).add_odd odd_one)
  have hhEq : (D*sigma 1 (t^2))*sigma 1 h=2^(a+5)*(h*t^2) := by
    rw [mul_right_comm D,← mul_assoc (2^(a+5))]
    exact hb
  exact ⟨h,hh,hho,hcore,t,odd_budget87 hho (hd.mul htodd) ho hhEq,rfl,ht,h3t,hct,hb,hrec,
    rational_bound ho (by positivity) hd.pos he⟩

-- Without a 3-part all omitted primes are inert. Their entire square,
-- including multiplicities, is the reduced numerator.
set_option maxHeartbeats 750000 in
private lemma numerator88 {t C N : ℕ} (ht : Squarefree t) (hn : 0<N)
    (h3 : ¬3 ∣ t) (hn3 : ¬3 ∣ N) (he : C*sigma 1 (t^2)=N*t^2) :
    C / Nat.gcd C N = t^2 := by
  have hp := phi_product t.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)
  rw [Nat.prod_primeFactors_of_squarefree ht] at hp
  have hs : ¬3 ∣ sigma 1 (t^2) := by
    intro h
    have hd := dvd_mul_of_dvd_right h C
    rw [he] at hd
    exact h3 (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp hd).resolve_left hn3))
  have hco : t.Coprime (sigma 1 (t^2)) := by
    rw [hp] at hs ⊢
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree ht]
    rw [Nat.coprime_prod_left_iff]
    intro p hpm
    rw [Nat.coprime_prod_right_iff]
    intro q _
    have hpr := Nat.prime_of_mem_primeFactors hpm
    apply hpr.coprime_iff_not_dvd.mpr
    intro h
    have h1 := (cyclotomic_prime_mod_three hpr h).resolve_left
      (fun heq => h3 (heq ▸ Nat.dvd_of_mem_primeFactors hpm))
    refine hs (dvd_trans ?_ (dvd_prod_of_mem (fun p : ℕ => p^2+p+1) hpm))
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod,h1]
  apply Nat.dvd_antisymm
  · exact (strip_divides hn).mpr (he ▸ dvd_mul_right C _)
  have hg := Nat.gcd_pos_of_pos_right C hn
  have hd : t^2 ∣ C / Nat.gcd C N * sigma 1 (t^2) := by
    apply (Nat.mul_dvd_mul_iff_left hg).mp
    rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),he]
    exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_right C N) _
  exact (hco.pow_left 2).dvd_of_dvd_mul_right hd

-- Adapted from @para1lel #276346 and A347261 H2 (sigma_mul_le87).
set_option maxHeartbeats 750000 in
private lemma abund_sigma_mul_le (d c : ℕ) (hd : 0 < d) (hc : 0 < c) :
    sigma 1 d * c ≤ sigma 1 (d * c) := by
  rw [sigma_one_apply, sigma_one_apply, Finset.sum_mul]
  have himg : ∑ x ∈ d.divisors.image (fun e => e * c), x = ∑ e ∈ d.divisors, e * c :=
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hc h)
  rw [← himg]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  exact Nat.mem_divisors.mpr
    ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors he) c, (Nat.mul_pos hd hc).ne'⟩

set_option maxHeartbeats 750000 in
private lemma abund_exclude {n d : ℕ} (hn : 0 < n) (he : 11*sigma 1 n = 32*n)
    (hd : d ∣ n) (hb : 32*d < 11*sigma 1 d) : False := by
  have hdp := Nat.pos_of_dvd_of_pos hd hn
  obtain ⟨c, hc⟩ := hd
  have hcp : 0 < c := Nat.pos_of_dvd_of_pos (Dvd.intro_left _ hc.symm) hn
  have hle := Nat.mul_le_mul_left 11 (abund_sigma_mul_le d c hdp hcp)
  rw [← hc, he] at hle
  have hlt := Nat.mul_lt_mul_of_pos_right hb hcp
  rw [mul_assoc, mul_assoc, ← hc] at hlt
  exact (not_lt_of_ge hle) hlt

set_option maxHeartbeats 750000 in
private lemma abund_two_sigma (a : ℕ) : sigma 1 (2^a) = 2*2^a - 1 := by
  have hg : sigma 1 (2^a) + 1 = 2 * 2^a := by
    rw [sigma_one_apply_prime_pow Nat.prime_two, ← pow_succ']
    simpa only [one_add_one_eq_two, mul_one] using geom_sum_mul_add (1 : ℕ) (a+1)
  omega

set_option maxHeartbeats 750000 in
private lemma abund_force_two {n : ℕ} (hn : 0 < n) (he : 11*sigma 1 n = 32*n)
    (q : ℕ) (hq : q ∣ 2*2^(n.factorization 2) - 1) (hc : Nat.Coprime q 32) : q ∣ n := by
  obtain ⟨m, hm⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr
    (le_refl (n.factorization 2))
  have hodd : Nat.Coprime 2 m := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have hd : 2^(n.factorization 2 + 1) ∣ n := by
      rw [pow_succ]
      exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq hm.symm)
    exact Nat.not_succ_le_self _ ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp hd)
  have hs : sigma 1 n = (2*2^(n.factorization 2) - 1) * sigma 1 m := by
    calc
      _ = sigma 1 (2^(n.factorization 2) * m) := congrArg (sigma 1) hm
      _ = _ := by rw [isMultiplicative_sigma.map_mul_of_coprime (hodd.pow_left _), abund_two_sigma]
  apply hc.dvd_of_dvd_mul_left
  rw [← he, hs]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hq _) _

set_option maxHeartbeats 750000 in
private lemma low_two {n : ℕ} (hn : 0<n) (he : 11*sigma 1 n=32*n) (hd : 121 ∣ n)
    (ht : 3 ∣ n) : n.factorization 2 ≤ 1 := by
  have hbase := (show Nat.Coprime 3 121 by decide).mul_dvd_of_dvd_of_dvd ht hd
  have hs : sigma 1 (3*121) = 4*133 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 121),
      show (121 : ℕ) = 11^2 by decide, sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
      sigma_one_apply]
    decide
  have exclude (a q : ℕ) (ha : 2^a ∣ n) (hq : q ∣ n) (hc : Nat.Coprime (2^a) q)
      (hb : Nat.Coprime (2^a*q) (3*121))
      (hlt : 32*(2^a*q*(3*121)) < 11*((2*2^a-1)*sigma 1 q*(4*133))) : False := by
    apply abund_exclude hn he (hb.mul_dvd_of_dvd_of_dvd (hc.mul_dvd_of_dvd_of_dvd ha hq) hbase)
    rw [isMultiplicative_sigma.map_mul_of_coprime hb,
      isMultiplicative_sigma.map_mul_of_coprime hc, hs, abund_two_sigma]
    exact hlt
  have force := abund_force_two hn he
  have hpow := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr (le_refl (n.factorization 2))
  generalize n.factorization 2 = a at force hpow ⊢
  by_contra h
  by_cases h7 : 7 ≤ a
  · exact exclude 7 1 ((pow_dvd_pow 2 h7).trans hpow) (one_dvd _) (by decide) (by decide)
      (by rw [sigma_one_apply]; decide)
  have hmin : 2 ≤ a := by omega
  have hmax : a ≤ 6 := by omega
  interval_cases a
  · exact exclude 2 7 hpow (force 7 (by decide) (by decide)) (by decide) (by decide)
      (by rw [sigma_one_apply]; decide)
  · exact exclude 3 5 hpow (force 5 (by decide) (by decide)) (by decide) (by decide)
      (by rw [sigma_one_apply]; decide)
  · exact exclude 4 31 hpow (force 31 (by decide) (by decide)) (by decide) (by decide)
      (by rw [sigma_one_apply]; decide)
  · exact exclude 5 7 hpow (force 7 (by decide) (by decide)) (by decide) (by decide)
      (by rw [sigma_one_apply]; decide)
  · exact exclude 6 127 hpow (force 127 (by decide) (by decide)) (by decide) (by decide)
      (by rw [sigma_one_apply]; decide)

-- Geometric sum argument adapted from @para1lel #276346 and A347261 H2.
set_option maxHeartbeats 750000 in
private lemma length_geom88 {n d p q : ℕ} (hd : d ∣ n)
    (hg : q ∣ ∑ i ∈ range d, p ^ i) : q ∣ ∑ i ∈ range n, p ^ i := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp_rw [pow_add, ← mul_sum]
    exact dvd_add ih (dvd_mul_of_dvd_right hg _)

set_option maxHeartbeats 750000 in
private lemma force_length88 {p q d n : ℕ} (hp : p.Prime) (hq : q.Prime) (h2 : ¬q ∣ 32)
    (hn : 0 < n) (he : 11 * sigma 1 n = 32 * n) (hd : 1 < d) (hL : d ∣ n.factorization p + 1)
    (hg : q ∣ ∑ i ∈ range d, p ^ i) : q ∣ n := by
  have hpn : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro hz
    rw [hz, zero_add] at hL
    exact hd.not_ge (Nat.le_of_dvd (by decide : 0 < 1) hL)
  have hs : q ∣ sigma 1 n := by
    rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hn.ne']
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hpn)
    change q ∣ sigma 1 (p ^ n.factorization p)
    rw [sigma_one_apply_prime_pow hp]
    exact length_geom88 hL hg
  exact (hq.dvd_mul.mp (show q ∣ 32 * n from he ▸ dvd_mul_of_dvd_right hs 11)).resolve_left h2

set_option maxHeartbeats 750000 in
private lemma no_three88 {n : ℕ} (hn : 0 < n) (he : 11 * sigma 1 n = 32 * n) (ht : ¬3 ∣ n) :
    Even (n.factorization 2) ∧ Even (n.factorization 11) ∧
    (∀ p ∈ n.primeFactors, p % 3 = 2 → Even (n.factorization p)) ∧
    (∀ p ∈ n.primeFactors, p % 3 = 1 → ¬3 ∣ n.factorization p + 1) ∧
    (3 ∣ n.factorization 11 + 1 → 7 ∣ n ∧ 19 ∣ n) := by
  have h11 : Nat.Prime 11 := by decide
  have hev {p : ℕ} (hp : p.Prime) (hr : p % 3 = 2) : Even (n.factorization p) := by
    rw [Nat.even_iff]
    by_contra hodd
    apply ht
    refine force_length88 hp Nat.prime_three (by decide) hn he (by decide : 1 < 2) (by omega) ?_
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add]
    omega
  refine ⟨hev Nat.prime_two rfl, hev h11 rfl, fun p hp => hev (Nat.mem_primeFactors.mp hp).1,
    ?_, ?_⟩
  · intro p hp hr hd
    apply ht
    refine force_length88 (Nat.mem_primeFactors.mp hp).1 Nat.prime_three (by decide) hn he
      (by decide : 1 < 3) hd ?_
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, pow_two, zero_add]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod 1 p, Nat.mul_mod, hr]
  · intro hd
    exact ⟨force_length88 h11 (by decide : Nat.Prime 7) (by decide) hn he (by decide : 1 < 3) hd
      (by decide), force_length88 h11 (by decide : Nat.Prime 19) (by decide) hn he
      (by decide : 1 < 3) hd (by decide)⟩

def H1 : Prop :=
  ∀ h : ℕ, 0<h → Odd h → (∀ p ∈ h.primeFactors, p=3 ∨ h.factorization p≠2) →
    let S := h.primeFactors.filter (fun p => Odd (h.factorization p))
    let v := ∑ p ∈ S, ((p+1).factorization 2+(h.factorization p+1).factorization 2-1)
    let a := v-5
    let C := 11*(2^(a+1)-1)*sigma 1 h
    let N := 2^(a+5)*h
    let t := (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[N.factorization 3-C.factorization 3+1] 1
    let m := h*t^2
    5 ≤ v → a ≤ 1 → 3 ∣ m → 121 ∣ m → Squarefree t → ¬3 ∣ t → h.Coprime t →
    sigma 1 m ≤ (2^(a+5)*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) →
    C*sigma 1 (t^2) ≠ N*t^2

def H2 : Prop :=
  ∀ h : ℕ, 0<h → Odd h → (∀ p ∈ h.primeFactors, p=3 ∨ h.factorization p≠2) →
    let S := h.primeFactors.filter (fun p => Odd (h.factorization p))
    let v := ∑ p ∈ S, ((p+1).factorization 2+(h.factorization p+1).factorization 2-1)
    let a := v-5
    let C := 11*(2^(a+1)-1)*sigma 1 h
    let N := 2^(a+5)*h
    let t := Nat.sqrt (C / Nat.gcd C N)
    let m := h*t^2
    let n := 2^a*m
    5 ≤ v → Even a → ¬3 ∣ n → 121 ∣ m → Squarefree t → h.Coprime t →
    C / Nat.gcd C N = t^2 → Even (n.factorization 11) →
    (∀ p ∈ n.primeFactors, p%3=2 → Even (n.factorization p)) →
    (∀ p ∈ n.primeFactors, p%3=1 → ¬3 ∣ n.factorization p+1) →
    (3 ∣ n.factorization 11+1 → 7 ∣ n ∧ 19 ∣ n) →
    sigma 1 m ≤ (2^(a+5)*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) →
    C*sigma 1 (t^2) ≠ N*t^2

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a347261_R1.H1 := by
  intro h1 h2 n hn hd
  obtain ⟨hn,he⟩ := hn
  obtain ⟨m,ho,hme,hm⟩ := extract88 hn he
  have h121 := ((by decide : Nat.Coprime 121 2).pow_right (n.factorization 2)).dvd_of_dvd_mul_left
    (show 121 ∣ 2^n.factorization 2*m by rwa [hme])
  obtain ⟨h,hh,hho,hcore,t,hv,hmt,ht,h3t,hct,hb,hr,hmax⟩ := get88 ho hm
  let S := h.primeFactors.filter (fun p => Odd (h.factorization p))
  let v := ∑ p ∈ S, ((p+1).factorization 2+(h.factorization p+1).factorization 2-1)
  change v=n.factorization 2+5 at hv
  have ha : v-5=n.factorization 2 := by omega
  have h5 : 5≤v := by omega
  by_cases h3 : 3 ∣ n
  · have h3m := ((by decide : Nat.Coprime 3 2).pow_right (n.factorization 2)).dvd_of_dvd_mul_left
      (show 3 ∣ 2^n.factorization 2*m by rwa [hme])
    specialize h1 h hh hho hcore
    dsimp only at h1
    rw [ha,hr,← hmt] at h1
    exact h1 h5 (low_two hn he hd h3) h3m h121 ht h3t hct hmax hb
  · have h3h : ¬3 ∣ h := by
      intro hd
      apply h3
      rw [← hme,hmt]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
    have hn3 := Nat.prime_three.coprime_iff_not_dvd.mp
      (((by decide : Nat.Coprime 3 2).pow_right (n.factorization 2+5)).mul_right
        (Nat.prime_three.coprime_iff_not_dvd.mpr h3h))
    have hs := numerator88 ht (by positivity) h3t hn3 hb
    obtain ⟨he2,he11,hp,hq,h719⟩ := no_three88 hn he h3
    specialize h2 h hh hho hcore
    dsimp only at h2
    have hroot : Nat.sqrt (t^2) = t := by rw [sq,Nat.sqrt_eq]
    rw [ha,hs,hroot,← hmt,hme] at h2
    exact h2 h5 he2 h3 h121 ht hct rfl he11 hp hq h719 hmax hb

end OMA.R_oeis_a347261_R1_H1_R1

