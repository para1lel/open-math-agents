import OMAReductions.R_oeis_a388012_R1

/-!
# A388012 for a square root divisible by nine

By @para1lel, following @DevinWatson (#112765) and Weiner (2000), Theorem 3.
For the two residue primes see @magnusbjorklof (#216841), @Rob1Ham's
five_thirds_residue_primes and our #276346. The arguments below adapt
our #271943 and #276259, including the cyclotomic lemma of @dk8827
(LTS Wiki 19566). No unmerged result is assumed.

Keep only the repeated prime powers h of s. Put C=3σ(h²), N=5h².
Starting at 1, replace x by the radical of the numerator of Cσ(x²)/N
in lowest terms. The first step already contains every simple prime
that is 2 modulo 3. At most v₃(N)−v₃(C) more steps are needed, since
each remaining prime supplies a factor of 3. A proper fixed point
would leave a squarefree cofactor y prime to three with y² dividing
σ(y²), impossible by the residue classes of the cyclotomic factors.

The two uniform tests on h below distinguish the presence of 11.
The length 2v₃(s)+1 cannot be a multiple of 15. The sixth power of the
3-part of σ(u²) is at most 8σ(u²) for u the cofactor prime to three.
-/

namespace OMA.R_oeis_a388012_R1_H2_R1
open Finset ArithmeticFunction

/- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
set_option maxHeartbeats 550000 in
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

set_option maxHeartbeats 550000 in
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

set_option maxHeartbeats 550000 in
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
set_option maxHeartbeats 550000 in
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

set_option maxHeartbeats 550000 in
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

set_option maxHeartbeats 550000 in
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

set_option maxHeartbeats 550000 in
private lemma rational_force {a b x y k U K : ℕ} (ha : 0 < a) (ho : Odd a) (he : 3*b=K*a)
    (hK : 0<K) (hy : 0 < y) (hd : y ∣ a*b) (hden : (K*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hb : 0<b := by have := Nat.mul_pos hK ha;omega
  have hex : (a:ℚ)/b = 3/K := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm]
    exact_mod_cast he.symm
  rw [hex] at hgap
  have hs : |(K:ℚ)*x-3*y| < 1 := by
    rw [show (K:ℚ)*x-3*y=((x:ℚ)/y-3/K)*(K*y) by field_simp,abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<K*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(K*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : K*x < 3*y+1 := by exact_mod_cast (show (K:ℚ)*x<3*y+1 by linarith)
  have h₂ : 3*y < K*x+1 := by exact_mod_cast (show (3:ℚ)*y<K*x+1 by linarith)
  have hxy : 3*y=K*x := by omega
  have hx : Odd x := by
    have hd' := Nat.mul_dvd_mul_left 3 hd
    rw [hxy,mul_left_comm 3,he,mul_left_comm a] at hd'
    exact (ho.mul ho).of_dvd_nat ((Nat.mul_dvd_mul_iff_left hK).mp hd')
  have hmatch : a*y=x*b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<3 by decide)
    rw [mul_left_comm 3 a,hxy,mul_left_comm 3 x,he];ring
  exact (hord hx).2 hmatch ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < K*k+1)).trans hden

set_option maxHeartbeats 550000 in
private lemma rational_bound {m K : ℕ} (hm : Odd m) (hK : 0 < K) (he : 3*sigma 1 m=K*m) :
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
  refine rational_force hm.pos hm he hK hy hdy ?_ hg hord
  apply le_trans _ hprod
  exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))

-- Adapted from #271943 and #276259 (Cube.lean and Ternary.lean).
-- From exponent four on, 13^e alone suffices for the sixth power.
set_option maxHeartbeats 550000 in
private lemma geom_size86 {p e : ℕ} (hp : 13 ≤ p) (he : 4 ≤ e) :
    (e + 1)^6 ≤ ∑ i ∈ range (e + 1), p^i := by
  induction e, he using Nat.le_induction with
  | base =>
    calc
      (4 + 1)^6 ≤ (13 : ℕ)^4 := by decide
      _ ≤ p^4 := Nat.pow_le_pow_left hp 4
      _ ≤ _ := single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by decide : 4 < 4 + 1))
  | succ e he ih =>
    rw [geom_sum_succ]
    calc
      (e + 1 + 1)^6 ≤ 13 * (e + 1)^6 := by
        have h := Nat.pow_le_pow_left (show 2 * (e + 1 + 1) ≤ 3 * (e + 1) by omega) 6
        rw [mul_pow, mul_pow] at h
        omega
      _ ≤ p * ∑ i ∈ range (e + 1), p^i := Nat.mul_le_mul hp ih
      _ ≤ _ := Nat.le_add_right _ _

set_option maxHeartbeats 550000 in
private lemma geom_depth86 {p e : ℕ} (hp : 2 ≤ p) (ho : p % 2 = 1) (hc : ¬ 3 ∣ p)
    (h5 : ¬ 5 ∣ p) (h7 : ¬ 7 ∣ p) (he : Even e) :
    (3^((∑ i ∈ range (e + 1), p^i : ℕ).factorization 3))^6 ≤
      (if p = 13 then 4 else 1) * (if p = 19 then 2 else 1) * ∑ i ∈ range (e + 1), p^i := by
  have hs : 0 < ∑ i ∈ range (e + 1), p^i := by
    rw [geom_sum_succ]
    exact Nat.succ_pos _
  have hl : 1 ≤ (if p = 13 then 4 else 1 : ℕ) * (if p = 19 then 2 else 1) := by
    split_ifs <;> decide
  have htriv := le_mul_of_one_le_left hs.le hl
  by_cases hd : 3 ∣ ∑ i ∈ range (e + 1), p^i
  · have hp1 : 1 ≤ p := by omega
    have hm : p % 3 = 1 := by
      by_contra hn
      obtain ⟨k, hk⟩ := he.two_dvd
      have h2 : p ≡ 2 [MOD 3] := by
        rw [Nat.dvd_iff_mod_eq_zero] at hc
        show p % 3 = 2 % 3
        omega
      have hsq : p^2 ≡ 1 [MOD 3] := (h2.pow 2).trans (by decide)
      have hpow : p^(e + 1) ≡ p [MOD 3] := by
        rw [hk, pow_succ, pow_mul]
        simpa only [one_pow, one_mul] using (hsq.pow k).mul_right p
      have hdiv := Nat.dvd_mul_right_of_dvd hd (p - 1)
      rw [geom_sum_mul_of_one_le hp1] at hdiv
      have hmod := (Nat.modEq_iff_dvd' (Nat.one_le_pow (e + 1) p (by omega))).mpr hdiv
      exact hn (hmod.trans hpow).symm
    have hd1 : 3 ∣ p - 1 := (Nat.modEq_iff_dvd' hp1).mp (show 1 ≡ p [MOD 3] from hm.symm)
    have hval := padicValNat.pow_sub_pow (show Odd 3 from ⟨1, rfl⟩) (show 1 < p by omega)
      hd1 hc (Nat.succ_ne_zero e)
    rw [one_pow, ← geom_sum_mul_of_one_le hp1, ← Nat.factorization_def _ Nat.prime_three,
      Nat.factorization_mul hs.ne' (by omega), Finsupp.add_apply,
      ← Nat.factorization_def _ Nat.prime_three, ← Nat.factorization_def _ Nat.prime_three,
      add_comm _ ((p - 1).factorization 3)] at hval
    rw [Nat.add_left_cancel hval]
    refine (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.succ_pos e) (Nat.ordProj_dvd _ 3)) 6).trans ?_
    have hp13 : 13 ≤ p := by omega
    by_cases he4 : 4 ≤ e
    · exact (geom_size86 hp13 he4).trans htriv
    have he2 := he.two_dvd
    rcases (show e = 0 ∨ e = 2 by omega) with rfl | rfl
    · simpa using hl
    rcases (show p = 13 ∨ p = 19 ∨ 27 ≤ p by omega) with rfl | rfl | h
    · norm_num [sum_range_succ]
    · norm_num [sum_range_succ]
    · apply le_trans _ htriv
      calc
        (2 + 1)^6 ≤ (27 : ℕ)^2 := by decide
        _ ≤ p^2 := Nat.pow_le_pow_left h 2
        _ ≤ _ := single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
          (mem_range.mpr (by decide : 2 < 2 + 1))
  · rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero, one_pow]
    exact hs.trans_le htriv

-- Each exceptional prime occurs only once in the product over prime factors.
set_option maxHeartbeats 550000 in
private lemma depth6_86 {u : ℕ} (ho : Odd u) (h3 : ¬ 3 ∣ u) (h5 : ¬ 5 ∣ u) (h7 : ¬ 7 ∣ u) :
    (3^((sigma 1 (u^2)).factorization 3))^6 ≤ 8 * sigma 1 (u^2) := by
  let f (p : ℕ) := ∑ i ∈ range ((u^2).factorization p + 1), p^i
  have hf (p : ℕ) (_ : p ∈ (u^2).primeFactors) : f p ≠ 0 := by
    unfold f
    rw [geom_sum_succ]
    exact Nat.succ_ne_zero _
  rw [sigma_one_apply, Nat.sum_divisors (pow_ne_zero 2 ho.pos.ne'), Nat.factorization_prod hf,
    Finsupp.finsetSum_apply, ← prod_pow_eq_pow_sum, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ (u^2).primeFactors, (if p = 13 then 4 else 1) * (if p = 19 then 2 else 1) * f p := by
      refine prod_le_prod' fun p hp => ?_
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hd := hp'.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
      have he : Even ((u^2).factorization p) := by
        rw [Nat.factorization_pow, two_smul, Finsupp.add_apply]
        exact ⟨_, rfl⟩
      exact geom_depth86 hp'.two_le (Nat.odd_iff.mp (ho.of_dvd_nat hd))
        (fun h => h3 (h.trans hd)) (fun h => h5 (h.trans hd)) (fun h => h7 (h.trans hd)) he
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq', prod_ite_eq']
      exact Nat.mul_le_mul_right _ (by split_ifs <;> decide)

set_option maxHeartbeats 550000 in
private lemma recover_three {w K : ℕ} (hw : 0 < w) (ho : Odd w) (h3 : 3 ∣ w)
    (h5 : ¬5 ∣ w) (h7 : ¬7 ∣ w) (hc : K.Coprime w) (he : 3*sigma 1 (w^2) = K*w^2) :
    let t := ordCompl[3] w
    0 < t ∧ Odd t ∧ ¬ 3 ∣ t ∧
      (let a := (sigma 1 (t^2)).factorization 3
       Odd a ∧ w^2 = 3^(a+1)*t^2 ∧ (3^a)^6 ≤ 8*sigma 1 (t^2)) := by
  let b := w.factorization 3
  let t := ordCompl[3] w
  have hw' : 3^b*t = w := Nat.ordProj_mul_ordCompl_eq_self w 3
  have ht : 0 < t := Nat.ordCompl_pos 3 hw.ne'
  have hto : Odd t := ho.of_dvd_nat (hw' ▸ dvd_mul_left t (3^b))
  have hct : Nat.Coprime 3 t := Nat.coprime_ordCompl Nat.prime_three hw.ne'
  have ht3 := Nat.prime_three.coprime_iff_not_dvd.mp hct
  have hk3 := Nat.prime_three.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left h3)
  have hk : K ≠ 0 := by omega
  have hw2 : w^2 = 3^(2*b)*t^2 := by
    rw [mul_comm 2 b, pow_mul, ← mul_pow, hw']
  have hg : ¬ 3 ∣ sigma 1 (3^(2*b)) := by
    rw [sigma_one_apply_prime_pow Nat.prime_three, geom_sum_succ]
    omega
  rw [hw2, isMultiplicative_sigma.map_mul_of_coprime ((hct.pow_right 2).pow_left (2*b))] at he
  have hv := congrArg (fun n : ℕ => n.factorization 3) he
  have hs := (sigma_pos 1 (3^(2*b)) (by positivity)).ne'
  have hu := (sigma_pos 1 (t^2) (by positivity)).ne'
  rw [Nat.factorization_mul (by decide : 3 ≠ 0) (mul_ne_zero hs hu),
    Nat.factorization_mul hs hu, Nat.factorization_mul hk (by positivity),
    Nat.factorization_mul (by positivity : 3^(2*b) ≠ 0) (by positivity : t^2 ≠ 0),
    Nat.prime_three.factorization_pow] at hv
  simp only [Finsupp.add_apply, Nat.prime_three.factorization_self, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hg, Nat.factorization_eq_zero_of_not_dvd hk3,
    Nat.factorization_eq_zero_of_not_dvd (Nat.prime_three.coprime_iff_not_dvd.mp (hct.pow_right 2)),
    zero_add, add_zero] at hv
  have htw : t ∣ w := hw' ▸ dvd_mul_left t (3^b)
  refine ⟨ht, hto, ht3, ?_, ?_, depth6_86 hto ht3 (fun hd => h5 (hd.trans htw)) (fun hd => h7 (hd.trans htw))⟩
  · change Odd ((sigma 1 (t^2)).factorization 3)
    rw [Nat.odd_iff]
    omega
  · change w^2 = 3^((sigma 1 (t^2)).factorization 3 + 1)*t^2
    rw [add_comm _ 1, hv, hw2]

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


set_option maxHeartbeats 550000 in
private lemma phi_product (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    sigma 1 ((∏ q ∈ S, q)^2) = ∏ q ∈ S, (q^2+q+1) := by
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (hs q hq)]
    simp [Finset.sum_range_succ]; ring
  · intro p hp q hq hpq
    exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow_left 2).pow_right 2


set_option maxHeartbeats 550000 in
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

-- Keep the full 3-part, even if 3 occurs only once in the root.
set_option maxHeartbeats 550000 in
private lemma split_core {w : ℕ} (hw : 0<w) :
    ∃ h t : ℕ, 0<h ∧ Squarefree t ∧ ¬3 ∣ t ∧ h.Coprime t ∧ w=h*t ∧
      ∀ q ∈ h.primeFactors, q=3 ∨ q^2 ∣ h := by
  let S := w.primeFactors.filter fun q => q ≠ 3 ∧ ¬ q^2 ∣ w
  obtain ⟨h,he⟩ : (∏ q ∈ S, q) ∣ w :=
    (prod_dvd_prod_of_subset S w.primeFactors (fun q => q)
      (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd w)
  have hd : h ∣ w := ⟨_, he.trans (mul_comm _ _)⟩
  have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hco : h.Coprime (∏ q ∈ S, q) := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨_, _, hn⟩ := Finset.mem_filter.mp hq
    apply Nat.Coprime.symm
    apply (hp q hq).coprime_iff_not_dvd.mpr
    intro hqh
    apply hn
    rw [sq, he]
    exact mul_dvd_mul (dvd_prod_of_mem (fun p => p) hq) hqh
  refine ⟨h,_,Nat.pos_of_dvd_of_pos hd hw,?_,?_,hco,he.trans (mul_comm _ _),?_⟩
  · exact squarefree_prod_of_pairwise_isCoprime (fun p h q k hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p h) (hp q k)).mpr hne))
      (fun p h => (hp p h).squarefree)
  · rw [← Nat.prime_three.coprime_iff_not_dvd,Nat.coprime_prod_right_iff]
    exact fun q hq => (Nat.coprime_primes Nat.prime_three (hp q hq)).mpr (mem_filter.mp hq).2.1.symm
  intro q hq
  obtain ⟨hpr,hqh,_⟩ := Nat.mem_primeFactors.mp hq
  have hqt := hco.of_dvd_left hqh
  refine or_iff_not_imp_left.mpr fun hne => ?_
  apply (hqt.pow_left 2).dvd_of_dvd_mul_left
  rw [← he]
  by_contra hn
  have hqs : q ∈ S := mem_filter.mpr ⟨hpr.mem_primeFactors (hqh.trans hd) hw.ne',hne,hn⟩
  exact hpr.coprime_iff_not_dvd.mp hqt (dvd_prod_of_mem (fun p => p) hqs)

-- Prime splitting argument of @para1lel (#270161, #269578) and @dk8827 (LTS Wiki #19566).
set_option maxHeartbeats 550000 in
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
set_option maxHeartbeats 550000 in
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
set_option maxHeartbeats 550000 in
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



/- The cofactor equation comes from the A388012 reduction of @DevinWatson #112765
   and the abundancy setting of Weiner (2000). For the two residue primes, see
   @magnusbjorklof #216841 and @Rob1Ham five_thirds_residue_primes. Here we
   isolate the source in an arbitrary square and use Φ₅(p)/5 directly. -/

set_option maxHeartbeats 550000 in
private lemma five_square_product {h : ℕ} (hh : 0 < h) :
    sigma 1 (h^2) = ∏ p ∈ h.primeFactors, ∑ i ∈ range (2*h.factorization p+1), p^i := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hh.ne')]
  simp only [Nat.primeFactors_pow h (by decide : (2:ℕ) ≠ 0), Nat.factorization_pow,
    Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id, mul_one]

set_option maxHeartbeats 550000 in
private lemma five_high {h : ℕ} (hh : 0<h) (hd : 5 ∣ sigma 1 (h^2)) :
    ∃ p ∈ h.primeFactors, p%5=1 ∧ 5 ∣ 2*h.factorization p+1 := by
  rw [five_square_product hh] at hd
  obtain ⟨p, hp, hsum⟩ := (Nat.prime_five.prime.dvd_finsetProd_iff _).mp hd
  let d := 2*h.factorization p+1
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hz : ∑ i ∈ range d, (p : ZMod 5)^i = 0 := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hsum
  have hpow : (p : ZMod 5)^d = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hz, zero_mul]
  have hne : (p : ZMod 5) ≠ 0 := by
    intro he
    rw [he, zero_pow (show d ≠ 0 from Nat.succ_ne_zero _)] at hpow
    exact zero_ne_one hpow
  have hodd : Odd d := ⟨_, rfl⟩
  have hp1 : (p : ZMod 5) = 1 := by
    apply orderOf_eq_one_iff.mp
    exact Nat.eq_one_of_dvd_coprimes (hodd.coprime_two_right.pow_right 2)
      (orderOf_dvd_of_pow_eq_one hpow) (ZMod.orderOf_dvd_card_sub_one hne)
  refine ⟨p, hp, (ZMod.natCast_eq_natCast_iff p 1 5).mp ?_, (ZMod.natCast_eq_zero_iff d 5).mp ?_⟩
  · simpa only [Nat.cast_one] using hp1
  · simpa only [hp1, one_pow, sum_const, card_range, nsmul_one] using hz

-- At p = 1 + 5k the cofactor Φ₅(p)/5 is itself 1 modulo 5 and exceeds 1.
set_option maxHeartbeats 550000 in
private lemma five_primitive_factor {p : ℕ} (hp : 1 < p) (hr : p%5=1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ range 5, p^i) ∧ IsPrimitiveRoot (p : ZMod q) 5 := by
  let k := p / 5
  have hpk : p = 1 + 5*k := by simpa only [hr] using (Nat.mod_add_div p 5).symm
  let c := 2*k + 10*k^2 + 25*k^3 + 25*k^4
  have hsize : 1 < 1 + 5*c := by dsimp [c]; omega
  have hphi : (∑ i ∈ range 5, p^i) = 5 * (1 + 5*c) := by
    rw [hpk]
    simp only [sum_range_succ, sum_range_zero, c]
    ring
  obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd hsize.ne'
  have hq5 : ¬ q ∣ 5 := by
    intro hd
    rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp hd] at hqc
    omega
  have hdiv : q ∣ ∑ i ∈ range 5, p^i := hphi.symm ▸ dvd_mul_of_dvd_right hqc 5
  refine ⟨q, hq, hdiv, ?_⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime q) := ⟨hq⟩
  let : NeZero ((5 : ℕ) : ZMod q) := NeZero.of_not_dvd (ZMod q) hq5
  apply Polynomial.isRoot_cyclotomic_iff.mp
  rw [Polynomial.cyclotomic_prime]
  simpa only [Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_X, Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hdiv

set_option maxHeartbeats 550000 in
private lemma second_five {t p : ℕ} (ht : 0<t) (hp : p ∈ t.primeFactors) (hr : p%5=1)
    (hd : 5 ∣ 2*t.factorization p+1) (he : 3*sigma 1 (t^2)=5*t^2) :
    ∃ q ∈ t.primeFactors, q%5=1 ∧ q≠p ∧ q ∣ ∑ i ∈ range 5, p^i := by
  obtain ⟨q, hq, hdiv, hroot⟩ := five_primitive_factor (Nat.prime_of_mem_primeFactors hp).one_lt hr
  let : Fact (Nat.Prime q) := ⟨hq⟩
  have hnz := hroot.ne_zero (by decide)
  have hres : q%5=1 := by
    have := (hroot.pow_eq_one_iff_dvd (q-1)).mp (ZMod.pow_card_sub_one_eq_one hnz)
    have := hq.one_lt
    omega
  have hne : q ≠ p := by
    rintro rfl
    exact hnz (ZMod.natCast_self q)
  have hsum : q ∣ ∑ i ∈ range (2*t.factorization p+1), p^i := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    simp only [Nat.cast_pow]
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (hroot.ne_one (by decide)))
    rw [geom_sum_mul, (hroot.pow_eq_one_iff_dvd _).mpr hd, sub_self]
  have hs : q ∣ sigma 1 (t^2) := by
    rw [five_square_product ht]
    exact hsum.trans (dvd_prod_of_mem _ hp)
  have hright : q ∣ 5*t^2 := he ▸ dvd_mul_of_dvd_right hs 3
  have hq5 : ¬ q ∣ 5 := Nat.not_dvd_of_pos_of_lt (by decide) (by have := hq.one_lt; omega)
  have hqt := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hright).resolve_left hq5)
  exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqt, ht.ne'⟩, hres, hne, hdiv⟩

set_option maxHeartbeats 550000 in
private lemma residue_source {t h y : ℕ} (ht : 0<t) (hh : 0<h) (hf : t=h*y)
    (hco : h.Coprime y) (h5 : 5 ∣ sigma 1 (h^2)) (he : 3*sigma 1 (t^2)=5*t^2) :
    ∃ p ∈ h.primeFactors, p%5=1 ∧ 5 ∣ 2*h.factorization p+1 ∧
      ∃ q ∈ t.primeFactors, q%5=1 ∧ q≠p ∧ q ∣ ∑ i ∈ range 5, p^i := by
  obtain ⟨p,hp,hr,hd⟩ := five_high hh h5
  have hpt := Nat.primeFactors_mono (show h ∣ t by rw [hf];exact dvd_mul_right _ _) ht.ne' hp
  have hyp := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
    (hco.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  have hy : y≠0 := by intro hy;rw [hf,hy,mul_zero] at ht;omega
  have hp' : t.factorization p=h.factorization p := by
    rw [hf,Nat.factorization_mul hh.ne' hy,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hyp,add_zero]
  exact ⟨p,hp,hr,hd,second_five ht hpt hr (by rwa [hp']) he⟩

set_option maxHeartbeats 550000 in
private lemma first_five {h t : ℕ} (ht : Squarefree t)
    (he : 3*sigma 1 (h^2)*sigma 1 (t^2) = 5*h^2*t^2) : 5 ∣ sigma 1 (h^2) := by
  have hh : 5 ∣ 3*sigma 1 (h^2)*sigma 1 (t^2) := by rw [he,mul_assoc];exact dvd_mul_right _ _
  have hnt : ¬ 5 ∣ sigma 1 (t^2) := by
    have hphi := phi_product t.primeFactors (fun _ hq => Nat.prime_of_mem_primeFactors hq)
    rw [Nat.prod_primeFactors_of_squarefree ht] at hphi
    rw [hphi,← Nat.prime_five.coprime_iff_not_dvd,Nat.coprime_prod_right_iff]
    exact fun p _ => Nat.prime_five.coprime_iff_not_dvd.mpr fun hp => by
      rcases cyclotomic_prime_mod_three Nat.prime_five hp with h|h <;> contradiction
  exact (Nat.prime_five.dvd_mul.mp ((Nat.prime_five.dvd_mul.mp hh).resolve_right hnt)).resolve_left (by decide)




set_option maxHeartbeats 550000 in
private lemma lengthGeom86 {n d p q : ℕ} (hd : d ∣ n)
    (hg : q ∣ ∑ i ∈ range d, p ^ i) : q ∣ ∑ i ∈ range n, p ^ i := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp_rw [pow_add, ← mul_sum]
    exact dvd_add ih (dvd_mul_of_dvd_right hg _)

set_option maxHeartbeats 550000 in
private lemma lengthPrime86 {s q : ℕ} (p d : ℕ) (ho : Odd s)
    (he : 3 * sigma 1 (s ^ 2) = 5 * s ^ 2)
    (hd : 1 < d) (hq : q.Prime) (h5 : ¬ q ∣ 5)
    (hg : q ∣ ∑ i ∈ range d, p ^ i)
    (hl : d ∣ 2 * s.factorization p + 1) : q ∣ s := by
  have hp : p ∈ (s ^ 2).primeFactors := by
    rw [Nat.primeFactors_pow s (by decide), ← Nat.support_factorization, Finsupp.mem_support_iff]
    intro hz
    simp [hz] at hl
    omega
  have hσ : q ∣ sigma 1 (s ^ 2) := by
    have hs : s ≠ 0 := by obtain ⟨k, hk⟩ := ho; omega
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hs)]
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hp)
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
    exact lengthGeom86 hl hg
  have hm : q ∣ 5 * s ^ 2 := he ▸ dvd_mul_of_dvd_right hσ 3
  exact hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hm).resolve_left h5)

set_option maxHeartbeats 550000 in
private lemma length86 {s : ℕ} (ho : Odd s) (h9 : 9 ∣ s)
    (he : 3 * sigma 1 (s ^ 2) = 5 * s ^ 2) :
    (5 ∣ 2 * s.factorization 3 + 1 → 11 ∣ s) ∧
    (3 ∣ 2 * s.factorization 3 + 1 → 13 ∣ s) ∧
    (5 ∣ 2 * s.factorization 13 + 1 → 30941 ∣ s) ∧
    (3 ∣ 2 * s.factorization 11 + 1 → 7 ∣ s) ∧
    (7 ∣ 2 * s.factorization 11 + 1 → 43 ∣ s) ∧
    (3 ∣ 2 * s.factorization 13 + 1 → 61 ∣ s) := by
  obtain ⟨_, rfl⟩ := h9
  refine ⟨lengthPrime86 3 5 ho he ?_ ?_ ?_ ?_, lengthPrime86 3 3 ho he ?_ ?_ ?_ ?_,
    lengthPrime86 13 5 ho he ?_ ?_ ?_ ?_, lengthPrime86 11 3 ho he ?_ ?_ ?_ ?_,
    lengthPrime86 11 7 ho he ?_ ?_ ?_ ?_, lengthPrime86 13 3 ho he ?_ ?_ ?_ ?_⟩
  all_goals norm_num [sum_range_succ]

-- Adapts the divisor comparison and prime-power splitting in our #276346,
-- following @DevinWatson's A388012 reduction (#112765) and Weiner (2000).
set_option maxHeartbeats 550000 in
private lemma join86 {s d a p : ℕ} (hd : d ∣ s ∧ sigma 1 (d ^ 2) = a)
    (hp : Nat.Prime p) (hc : Nat.Coprime d p) (h : p ∣ s) :
    d * p ∣ s ∧ sigma 1 ((d * p) ^ 2) = a * (1 + p + p ^ 2) := by
  refine ⟨hc.mul_dvd_of_dvd_of_dvd hd.1 h, ?_⟩
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hc.pow 2 2), hd.2,
    sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]

set_option maxHeartbeats 550000 in
private lemma exclude86 {s d a p : ℕ} (hs : 0 < s)
    (he : 3 * sigma 1 (s ^ 2) = 5 * s ^ 2) (hd : d ∣ s ∧ sigma 1 (d ^ 2) = a)
    (hp : Nat.Prime p) (hc : Nat.Coprime d p)
    (hb : 5 * (d * p) ^ 2 < 3 * (a * (1 + p + p ^ 2))) : ¬p ∣ s := by
  intro h
  obtain ⟨hdp, ha⟩ := join86 hd hp hc h
  rw [← ha] at hb
  have hpos := Nat.pos_of_dvd_of_pos hdp hs
  obtain ⟨c, rfl⟩ := hdp
  have hcpos := Nat.pos_of_dvd_of_pos (dvd_mul_left c (d * p)) hs
  have hle := OMA.R_oeis_a388012_R1.sigma_mul_le ((d * p) ^ 2) (c ^ 2)
    (by positivity) (by positivity)
  rw [mul_pow (d * p)] at he
  apply lt_irrefl (5 * ((d * p) ^ 2 * c ^ 2))
  calc
    _ = 5 * (d * p) ^ 2 * c ^ 2 := (mul_assoc _ _ _).symm
    _ < 3 * sigma 1 ((d * p) ^ 2) * c ^ 2 := Nat.mul_lt_mul_of_pos_right hb (by positivity)
    _ = 3 * (sigma 1 ((d * p) ^ 2) * c ^ 2) := mul_assoc _ _ _
    _ ≤ 3 * sigma 1 ((d * p) ^ 2 * c ^ 2) := Nat.mul_le_mul_left _ hle
    _ = _ := he

set_option maxHeartbeats 550000 in
private lemma small86 {s : ℕ} (ho : Odd s) (h9 : 9 ∣ s)
    (he : 3 * sigma 1 (s ^ 2) = 5 * s ^ 2) :
    (¬7 ∣ s) ∧ (11 ∣ s → 121 ∣ s ∧ ¬13 ∣ s ∧ ¬17 ∣ s ∧ ¬19 ∣ s ∧ ¬23 ∣ s ∧ ¬31 ∣ s ∧ ¬43 ∣ s) ∧
    (13 ∣ s → ¬17 ∣ s ∧ ¬19 ∣ s ∧ ¬23 ∣ s) := by
  have hs : 0 < s := by
    obtain ⟨k, hk⟩ := ho
    omega
  have b9 : 9 ∣ s ∧ sigma 1 (9 ^ 2) = 121 := by
    refine ⟨h9, ?_⟩
    rw [show (9 : ℕ) ^ 2 = 3 ^ 4 by decide, sigma_one_apply_prime_pow Nat.prime_three]
    decide
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p19 : Nat.Prime 19 := by norm_num
  have p23 : Nat.Prime 23 := by norm_num
  have h7 := exclude86 hs he b9 p7 (by decide) (by decide)
  refine ⟨h7, ?_, ?_⟩
  · intro h11
    have b11 := join86 b9 p11 (by decide) h11
    refine ⟨?_, exclude86 hs he b11 p13 (by decide) (by decide),
      exclude86 hs he b11 p17 (by decide) (by decide),
      exclude86 hs he b11 p19 (by decide) (by decide),
      exclude86 hs he b11 p23 (by decide) (by decide),
      exclude86 hs he b11 (by norm_num : Nat.Prime 31) (by decide) (by decide),
      exclude86 hs he b11 (by norm_num : Nat.Prime 43) (by decide) (by decide)⟩
    by_contra h121
    obtain ⟨u, rfl⟩ := h11
    have hu : ¬11 ∣ u := by omega
    have hc := (p11.coprime_iff_not_dvd.mpr hu).pow 2 2
    have hσ : sigma 1 (11 ^ 2) = 133 := by rw [sigma_one_apply_prime_pow p11]; decide
    have hd : 7 ∣ 5 * (11 * u) ^ 2 := by
      rw [← he, mul_pow, isMultiplicative_sigma.map_mul_of_coprime hc, hσ]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 7 ∣ 133) _) _
    exact h7 (p7.dvd_of_dvd_pow ((p7.dvd_mul.mp hd).resolve_left (by decide)))
  · intro h13
    have b13 := join86 b9 p13 (by decide) h13
    exact ⟨exclude86 hs he b13 p17 (by decide) (by decide),
      exclude86 hs he b13 p19 (by decide) (by decide),
      exclude86 hs he b13 p23 (by decide) (by decide)⟩

/- The prime 11 occurs to at least the second power in the root. -/
def H1 : Prop :=
  ∀ h : ℕ, 0<h → Odd h → 9 ∣ h → ¬5 ∣ h → (∀ p ∈ h.primeFactors, p^2 ∣ h) →
    let C := 3*sigma 1 (h^2)
    let N := 5*h^2
    let a := N.factorization 3 - C.factorization 3
    let t := (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[a+1] 1
    let s := h*t
    let u := ordCompl[3] s
    let b := (sigma 1 (u^2)).factorization 3
    let L := 2*s.factorization 3+1
    Squarefree t → ¬3 ∣ t → h.Coprime t → ¬5 ∣ s → ¬7 ∣ s →
    Odd b → s^2=3^(b+1)*u^2 → (3^b)^6 ≤ 8*sigma 1 (u^2) →
    sigma 1 (s^2) ≤ (5*s.primeFactors.card+1)^(2^(s.primeFactors.card*2)) →
    ∀ p ∈ h.primeFactors, p%5=1 → 5 ∣ 2*h.factorization p+1 →
    ∀ q ∈ s.primeFactors, q%5=1 → q≠p → q ∣ ∑ i ∈ range 5,p^i →
    121 ∣ s → ¬13 ∣ s → ¬17 ∣ s → ¬19 ∣ s → ¬23 ∣ s → ¬31 ∣ s → ¬43 ∣ s →
    ¬3 ∣ L → ¬3 ∣ 2*s.factorization 11+1 → ¬7 ∣ 2*s.factorization 11+1 →
    C*sigma 1 (t^2) ≠ N*t^2

/- The prime 11 is absent. -/
def H2 : Prop :=
  ∀ h : ℕ, 0<h → Odd h → 9 ∣ h → ¬5 ∣ h → (∀ p ∈ h.primeFactors, p^2 ∣ h) →
    let C := 3*sigma 1 (h^2)
    let N := 5*h^2
    let a := N.factorization 3 - C.factorization 3
    let t := (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[a+1] 1
    let s := h*t
    let u := ordCompl[3] s
    let b := (sigma 1 (u^2)).factorization 3
    let L := 2*s.factorization 3+1
    Squarefree t → ¬3 ∣ t → h.Coprime t → ¬5 ∣ s → ¬7 ∣ s →
    Odd b → s^2=3^(b+1)*u^2 → (3^b)^6 ≤ 8*sigma 1 (u^2) →
    sigma 1 (s^2) ≤ (5*s.primeFactors.card+1)^(2^(s.primeFactors.card*2)) →
    ∀ p ∈ h.primeFactors, p%5=1 → 5 ∣ 2*h.factorization p+1 →
    ∀ q ∈ s.primeFactors, q%5=1 → q≠p → q ∣ ∑ i ∈ range 5,p^i →
    ¬11 ∣ s → ¬5 ∣ L → (3 ∣ L → 13 ∣ s) →
    (13 ∣ s → ¬17 ∣ s ∧ ¬19 ∣ s ∧ ¬23 ∣ s) →
    (5 ∣ 2*s.factorization 13+1 → 30941 ∣ s) → (3 ∣ 2*s.factorization 13+1 → 61 ∣ s) →
    C*sigma 1 (t^2) ≠ N*t^2

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a388012_R1.H2 := by
  intro h1 h2 s ho h9 h5 he
  have hc5 := Nat.prime_five.coprime_iff_not_dvd.mpr h5
  have hs5 : sigma 1 5 = 6 := by rw [sigma_one_apply];decide
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc5.pow_right 2),hs5] at he
  have hs : 3*sigma 1 (s^2)=5*s^2 := by omega
  obtain ⟨h7,h11,h13⟩ := small86 ho h9 hs
  obtain ⟨hL5,hL3,h135,h113,h117,h133⟩ := length86 ho h9 hs
  obtain ⟨_,_,_,hodd,heq,h6⟩ := recover_three ho.pos ho ((show 3 ∣ 9 by decide).trans h9) h5 h7 hc5 hs
  have hmax := rational_bound ho.pow (by decide : 0<5) hs
  rw [Nat.primeFactors_pow _ two_ne_zero] at hmax
  obtain ⟨h,t,hh,ht,h3t,hct,rfl,hcore⟩ := split_core ho.pos
  let C := 3*sigma 1 (h^2)
  let N := 5*h^2
  have hn : 0<N := by unfold N;positivity
  have hc : 0<C := Nat.mul_pos (by decide) (sigma_pos 1 (h^2) (pow_ne_zero 2 hh.ne'))
  have hb : C*sigma 1 (t^2)=N*t^2 := by
    unfold C N
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime ((hct.pow_left 2).pow_right 2),
      ← mul_assoc,← mul_assoc] at hs
    exact hs
  have htN : t.Coprime N := ((hc5.symm.of_dvd_left (dvd_mul_left _ _))).mul_right (hct.symm.pow_right 2)
  have hrec := recover_tail ht h3t hn hb (tail_budget ht h3t hc hn hb htN)
  have hho := ho.of_dvd_nat (dvd_mul_right h t)
  have h5h : ¬5 ∣ h := fun hd => h5 (hd.trans (dvd_mul_right _ _))
  have h9h : 9 ∣ h := ((Nat.prime_three.coprime_iff_not_dvd.mpr h3t).pow_left 2).dvd_of_dvd_mul_right h9
  have hpow (p) (hp : p ∈ h.primeFactors) : p^2 ∣ h := by
    rcases hcore p hp with rfl|hd
    · exact h9h
    · exact hd
  obtain ⟨p,hp,hpr,hpd,q,hq,hqr,hne,hqd⟩ := residue_source ho.pos hh rfl hct (first_five ht hb) hs
  have f1 := h1 h hh hho h9h h5h hpow
  have f2 := h2 h hh hho h9h h5h hpow
  dsimp only at f1 f2
  rw [hrec] at f1 f2
  by_cases hel : 11 ∣ h*t
  · obtain ⟨h121,hn13,hn17,hn19,hn23,hn31,hn43⟩ := h11 hel
    exact f1 ht h3t hct h5 h7 hodd heq h6 hmax p hp hpr hpd q hq hqr hne hqd h121 hn13 hn17 hn19 hn23 hn31 hn43
      (mt hL3 hn13) (mt h113 h7) (mt h117 hn43) hb
  · exact f2 ht h3t hct h5 h7 hodd heq h6 hmax p hp hpr hpd q hq hqr hne hqd hel (mt hL5 hel) hL3 h13 h135 h133 hb

end OMA.R_oeis_a388012_R1_H2_R1

