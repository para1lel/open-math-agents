import OMAReductions.R_oeis_a348033_R1_H2_R1_H1_R1

-- Reduction oeis-a348033.R1.H2.R1.H1.R1.H2.R1 of step oeis-a348033.R1.H2.R1.H1.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a348033_R1_H2_R1_H1_R1_H2_R1
-- This targets the multiplier-two statement in the repository. OEIS A019278
-- itself permits other integral multipliers. We follow @EN1AK #203634,
-- @JensFred #126443, @YevhenDiachenko0 #76479 and @NickPlaysCrypto #249409.
-- The joint support bound and geometric fifth-power estimate adapt our
-- #271943 and #272054, following @Value-DD #131112 and the background in
-- Tomohiro Yamada, doi:10.5802/jtnb.1121, Corollary 1.5.
open Finset ArithmeticFunction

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

set_option maxHeartbeats 550000 in
set_option maxHeartbeats 850000 in
private lemma super_force {a b x y k U : ℕ} (ha : 0 < a) (ho : Odd a) (he : b=2*a)
    (hy : 0 < y) (hd : y ∣ a*b) (hden : (2*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hex : (a:ℚ)/b = 1/2 := by rw [he];push_cast;field_simp
  rw [hex] at hgap
  have hs : |2*(x:ℚ)-y| < 1 := by
    rw [show 2*(x:ℚ)-y=((x:ℚ)/y-1/2)*(2*y) by field_simp,abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<2*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(2*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : 2*x < y+1 := by exact_mod_cast (show 2*(x:ℚ)<y+1 by linarith)
  have h₂ : y < 2*x+1 := by exact_mod_cast (show (y:ℚ)<2*x+1 by linarith)
  have hxy : y=2*x := by omega
  have hx : Odd x := by
    rw [he,hxy,mul_left_comm a] at hd
    exact (ho.mul ho).of_dvd_nat ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd)
  have hyb := (hord hx).2 (by rw [he,hxy];ring)
  exact hyb ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < 2*k+1)).trans hden

set_option maxHeartbeats 850000 in
private lemma both_bounds {n M U : ℕ} (hn : Odd n) (hM : Odd M)
    (hs : sigma 1 n=M) (ht : sigma 1 M=2*n)
    (hu : 0 < U)
    (hbound : (2*(n.primeFactors.card+M.primeFactors.card)+1)*
      ((∏ p ∈ n.primeFactors, (if p ≤ U then p else 1)*(if sigma 1 (p^n.factorization p) ≤ U then sigma 1 (p^n.factorization p) else 1))*
       (∏ p ∈ M.primeFactors, (if p ≤ U then p else 1)*(if sigma 1 (p^M.factorization p) ≤ U then sigma 1 (p^M.factorization p) else 1))) ≤ U) :
    2*(n*M) ≤ U := by
  have hn0 := hn.pos
  have hM0 := hM.pos
  have sn : 0 < sigma 1 n := by omega
  have sM : 0 < sigma 1 M := by omega
  have hle : n ≤ sigma 1 n := by
    rw [sigma_one_apply]
    exact single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hn0.ne'⟩)
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product hn0 hn hu
  obtain ⟨X,Y,hY,hXY,hdY,hwY,hG,hOrd⟩ := super_product hM0 hM hu
  have he : sigma 1 n*sigma 1 M=2*(n*M) := by rw [hs,ht];ring
  rw [← he]
  refine super_force (Nat.mul_pos hn0 hM0) (hn.mul hM) he (Nat.mul_pos hy hY) ?_
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul hwy hwY)).trans hbound) ?_
    (merge_order hn0 hM0 hy hY hord hOrd)
  · rw [mul_mul_mul_comm n M];exact mul_dvd_mul hdy hdY
  · simp only [Nat.cast_mul,mul_div_mul_comm,Nat.cast_add,add_div]
    exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hle))
      (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) hg hG

set_option maxHeartbeats 850000 in
private lemma joint_size {n M : ℕ} (hn : Odd n) (hM : Odd M)
    (hs : sigma 1 n=M) (ht : sigma 1 M=2*n) :
    let k := n.primeFactors.card+M.primeFactors.card
    2*(n*M) ≤ (2*k+1)^(2^(k*2)) := by
  let k := n.primeFactors.card+M.primeFactors.card
  let w (m : ℕ) (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  let s (m : ℕ) := m.primeFactors ×ˢ (univ : Finset Bool)
  have hw (m : ℕ) (i : ℕ × Bool) (hi : i ∈ s m) : 0 < w m i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  have hw' (i) (hi : i ∈ (s n).disjSum (s M)) : 0 < Sum.elim (w n) (w M) i := by
    cases i with
    | inl i => exact hw n i (by simpa using hi)
    | inr i => exact hw M i (by simpa using hi)
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (2*k+1) _ hw' 1 Nat.one_pos
  rw [mul_one,card_disjSum] at hmax
  simp only [s,card_product,show (univ : Finset Bool).card = 2 by decide,← add_mul] at hmax
  refine le_trans (both_bounds hn hM hs ht (lt_of_lt_of_le (by positivity) hU) ?_) hmax
  rw [mul_one,prod_disjSum] at hprod
  simp only [s,prod_product,Fintype.prod_bool,Sum.elim_inl,Sum.elim_inr,w,if_true,if_false,
    Bool.false_eq_true] at hprod
  simpa only [k,mul_comm (if sigma 1 _ ≤ U then sigma 1 _ else 1)] using hprod

-- The sum parity argument adapts @para1lel's odd_sigma_square for oeis-a339599.R1.H2.R1.
set_option maxHeartbeats 850000 in
private lemma super_geom_odd {p : ℕ} (hp : Odd p) (a : ℕ) :
    Odd (∑ i ∈ range (a + 1), p ^ i) ↔ Even a := by
  rw [odd_sum_iff_odd_card_odd, filter_eq_self.mpr (fun i _ => hp.pow),
    card_range, Nat.odd_add_one, Nat.not_odd_iff_even]

-- Adapted from our a67/Cube.lean geometric sum estimate and LTE argument.
set_option maxHeartbeats 850000 in
private lemma geom_fifth_size {p e : ℕ} (hp : 11 ≤ p) (he : 4 ≤ e) :
    (e + 1)^5 ≤ ∑ i ∈ range (e + 1), p^i := by
  induction e, he using Nat.le_induction with
  | base =>
    have h := Nat.pow_le_pow_left hp 4
    norm_num [sum_range_succ] at h ⊢
    omega
  | succ e he ih =>
    rw [geom_sum_succ]
    calc
      (e + 1 + 1)^5 ≤ 11 * (e + 1)^5 := by
        have h := Nat.pow_le_pow_left (show 2 * (e + 1 + 1) ≤ 3 * (e + 1) by omega) 5
        rw [mul_pow, mul_pow] at h
        norm_num at h
        omega
      _ ≤ p * ∑ i ∈ range (e + 1), p^i := Nat.mul_le_mul hp ih
      _ ≤ _ := Nat.le_add_right _ _

set_option maxHeartbeats 850000 in
private lemma geom_fifth {p e : ℕ} (hp : 5 ≤ p) (ho : Odd p) (he : Even e) :
    (5^((∑ i ∈ range (e + 1), p^i : ℕ).factorization 5))^5 ≤ ∑ i ∈ range (e + 1), p^i := by
  have hs : 0 < ∑ i ∈ range (e + 1), p^i := by
    rw [geom_sum_succ]
    exact Nat.succ_pos _
  by_cases hd : 5 ∣ ∑ i ∈ range (e + 1), p^i
  · have hp1 : 1 ≤ p := by omega
    have hm : p % 5 = 1 := by
      have hdiv := Nat.dvd_mul_right_of_dvd hd (p - 1)
      rw [geom_sum_mul_of_one_le hp1] at hdiv
      have hmod := (Nat.modEq_iff_dvd' (Nat.one_le_pow (e + 1) p (by omega))).mpr hdiv
      have hf : p^5 ≡ p [MOD 5] := by
        have hr : p ≡ p % 5 [MOD 5] := by simp [Nat.ModEq]
        refine (hr.pow 5).trans (Nat.ModEq.trans ?_ hr.symm)
        have hlt := Nat.mod_lt p (by decide : 0 < 5)
        interval_cases p % 5 <;> decide
      have hcycle (j : ℕ) : p^(4 * j + 1) ≡ p [MOD 5] := by
        induction j with
        | zero => simp [Nat.ModEq]
        | succ j ih =>
          rw [show 4 * (j + 1) + 1 = 4 * j + 1 + 4 by omega, pow_add]
          exact (ih.mul_right (p^4)).trans (by rw [← pow_succ']; exact hf)
      obtain ⟨k, hk⟩ := he.two_dvd
      have hsquare := hmod.pow (e + 1)
      rw [one_pow, ← pow_mul, show (e + 1) * (e + 1) = 4 * (k * (k + 1)) + 1 by rw [hk]; ring] at hsquare
      exact (hsquare.trans (hcycle _)).symm
    have hp11 : 11 ≤ p := by obtain ⟨k, hk⟩ := ho; omega
    have hc : ¬ 5 ∣ p := by rw [Nat.dvd_iff_mod_eq_zero, hm]; decide
    have hd1 : 5 ∣ p - 1 := (Nat.modEq_iff_dvd' hp1).mp (show 1 ≡ p [MOD 5] from hm.symm)
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hval := padicValNat.pow_sub_pow (show Odd 5 from ⟨2, rfl⟩) (show 1 < p by omega)
      hd1 hc (Nat.succ_ne_zero e)
    rw [one_pow, ← geom_sum_mul_of_one_le hp1, ← Nat.factorization_def _ Nat.prime_five,
      Nat.factorization_mul hs.ne' (by omega), Finsupp.add_apply,
      ← Nat.factorization_def _ Nat.prime_five, ← Nat.factorization_def _ Nat.prime_five,
      add_comm _ ((p - 1).factorization 5)] at hval
    rw [Nat.add_left_cancel hval]
    by_cases he4 : 4 ≤ e
    · exact (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.succ_pos e) (Nat.ordProj_dvd _ 5)) 5).trans
        (geom_fifth_size hp11 he4)
    · rw [Nat.factorization_eq_zero_of_not_dvd (show ¬ 5 ∣ e + 1 by omega), pow_zero, one_pow]
      exact hs
  · rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero, one_pow]
    exact hs

/- A local power bound per geometric sum gives a bound for the entire
p-part. The multiplier can account for one exceptional prime. -/
set_option maxHeartbeats 850000 in
private lemma part_product {p k : ℕ} (s : Finset ℕ) (f g : ℕ → ℕ)
    (hpos : ∀ i ∈ s, 0 < f i) (h : ∀ i ∈ s, (p^(f i).factorization p)^k ≤ g i*f i) :
    (p^(s.prod f).factorization p)^k ≤ s.prod g * s.prod f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h0 := hpos i (mem_insert_self i s)
    have hs (j : ℕ) (hj : j ∈ s) := hpos j (mem_insert_of_mem hj)
    have hh := ih hs (fun j hj => h j (mem_insert_of_mem hj))
    rw [prod_insert hi,prod_insert hi,Nat.factorization_mul h0.ne' (prod_pos hs).ne',
      Finsupp.add_apply,pow_add,mul_pow,mul_mul_mul_comm (g i)]
    exact Nat.mul_le_mul (h i (mem_insert_self i s)) hh

set_option maxHeartbeats 850000 in
private lemma part_of_square {n p k : ℕ} (hn : Odd n) (hM : Odd (sigma 1 n))
    (h3 : ¬3 ∣ n)
    (h : ∀ r e : ℕ, 5 ≤ r → Odd r → ¬3 ∣ r → Even e →
      (p^((∑ i ∈ range (e+1), r^i : ℕ).factorization p))^k ≤ ∑ i ∈ range (e+1), r^i) :
    (p^((sigma 1 n).factorization p))^k ≤ sigma 1 n := by
  rw [sigma_one_apply,Nat.sum_divisors hn.pos.ne'] at hM ⊢
  let f (r : ℕ) := ∑ i ∈ range (n.factorization r+1), r^i
  have hp (r : ℕ) (_ : r ∈ n.primeFactors) : 0 < f r := by
    unfold f; rw [geom_sum_succ];omega
  have hl (r : ℕ) (hr : r ∈ n.primeFactors) : (p^(f r).factorization p)^k ≤ 1*f r := by
    have hd := Nat.dvd_of_mem_primeFactors hr
    have ho := hn.of_dvd_nat hd
    have hc : ¬3 ∣ r := fun he => h3 (he.trans hd)
    have he := (super_geom_odd ho _).mp (hM.of_dvd_nat (dvd_prod_of_mem f hr))
    have h2 := (Nat.prime_of_mem_primeFactors hr).two_le
    have h1 := Nat.odd_iff.mp ho
    rw [one_mul]; exact h r _ (by omega) ho hc he
  simpa only [prod_const_one,one_mul] using part_product n.primeFactors f (fun _ => 1) hp hl

-- The residue and LTE arguments adapt geom_fifth from our @para1lel #272054.
set_option maxHeartbeats 850000 in
private lemma pair101_geom {p e : ℕ} (hp : 5 ≤ p)
    (hd : 5 ∣ ∑ i ∈ range (2 * e + 1), p^i) :
    p % 5 = 1 ∧ ∀ k : ℕ, 5^k ∣ (∑ i ∈ range (2 * e + 1), p^i) → 5^k ∣ 2 * e + 1 := by
  have hp1 : 1 ≤ p := by omega
  have hm : p % 5 = 1 := by
    have hdiv := Nat.dvd_mul_right_of_dvd hd (p - 1)
    rw [geom_sum_mul_of_one_le hp1] at hdiv
    have hmod := (Nat.modEq_iff_dvd' (Nat.one_le_pow (2 * e + 1) p (by omega))).mpr hdiv
    have hf : p^5 ≡ p [MOD 5] := by
      have hr : p ≡ p % 5 [MOD 5] := by simp [Nat.ModEq]
      refine (hr.pow 5).trans (Nat.ModEq.trans ?_ hr.symm)
      have hlt := Nat.mod_lt p (by decide : 0 < 5)
      interval_cases p % 5 <;> decide
    have hcycle (j : ℕ) : p^(4 * j + 1) ≡ p [MOD 5] := by
      induction j with
      | zero => simp [Nat.ModEq]
      | succ j ih =>
        rw [show 4 * (j + 1) + 1 = 4 * j + 1 + 4 by omega, pow_add]
        exact (ih.mul_right (p^4)).trans (by rw [← pow_succ']; exact hf)
    have hsquare := hmod.pow (2 * e + 1)
    rw [one_pow, ← pow_mul, show (2 * e + 1) * (2 * e + 1) = 4 * (e * (e + 1)) + 1 by ring] at hsquare
    exact (hsquare.trans (hcycle _)).symm
  have hs : 0 < ∑ i ∈ range (2 * e + 1), p^i := by
    rw [geom_sum_succ]
    exact Nat.succ_pos _
  have hc : ¬ 5 ∣ p := by rw [Nat.dvd_iff_mod_eq_zero, hm]; decide
  have hd1 : 5 ∣ p - 1 := (Nat.modEq_iff_dvd' hp1).mp (show 1 ≡ p [MOD 5] from hm.symm)
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hval := padicValNat.pow_sub_pow (show Odd 5 from ⟨2, rfl⟩) (show 1 < p by omega)
    hd1 hc (Nat.succ_ne_zero (2 * e))
  rw [one_pow, ← geom_sum_mul_of_one_le hp1, ← Nat.factorization_def _ Nat.prime_five,
    Nat.factorization_mul hs.ne' (by omega), Finsupp.add_apply,
    ← Nat.factorization_def _ Nat.prime_five, ← Nat.factorization_def _ Nat.prime_five,
    add_comm _ ((p - 1).factorization 5)] at hval
  refine ⟨hm, fun k hk => ?_⟩
  rw [Nat.prime_five.pow_dvd_iff_le_factorization hs.ne', Nat.add_left_cancel hval] at hk
  exact (Nat.prime_five.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr hk

set_option maxHeartbeats 850000 in
private lemma pair101 {u : ℕ} (hu : Odd u) (h3 : ¬ 3 ∣ u) (h5 : 25 ∣ sigma 1 (u^2)) :
    (∃ p ∈ u.primeFactors, p % 5 = 1 ∧ 25 ∣ 2 * u.factorization p + 1) ∨
    (∃ p ∈ u.primeFactors, ∃ r ∈ u.primeFactors, p < r ∧ p % 5 = 1 ∧ r % 5 = 1 ∧
      5 ∣ 2 * u.factorization p + 1 ∧ 5 ∣ 2 * u.factorization r + 1) := by
  let f (p : ℕ) := ∑ i ∈ range (2 * u.factorization p + 1), p^i
  have hprod : sigma 1 (u^2) = ∏ p ∈ u.primeFactors, f p := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) (pow_ne_zero 2 hu.pos.ne'),
      Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow u (by decide : 2 ≠ 0),
      Nat.factorization_pow]
    refine prod_congr rfl fun p hp => ?_
    simp only [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp), Finsupp.smul_apply,
      smul_eq_mul, f]
  have lower (p : ℕ) (hp : p ∈ u.primeFactors) : 5 ≤ p := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hne : p ≠ 3 := fun he => h3 (he ▸ hd)
    obtain ⟨k, hk⟩ := hu.of_dvd_nat hd
    omega
  rw [hprod] at h5
  obtain ⟨p, hp, hd⟩ := (Nat.prime_five.prime.dvd_finsetProd_iff f).mp
    (dvd_trans (by decide : 5 ∣ 25) h5)
  obtain ⟨hm, hv⟩ := pair101_geom (e := u.factorization p) (lower p hp) hd
  rw [← mul_prod_erase _ f hp] at h5
  by_cases hr : 5 ∣ ∏ r ∈ u.primeFactors.erase p, f r
  · obtain ⟨r, hr, hdr⟩ := (Nat.prime_five.prime.dvd_finsetProd_iff f).mp hr
    obtain ⟨hne, hr⟩ := mem_erase.mp hr
    obtain ⟨hmr, hvr⟩ := pair101_geom (e := u.factorization r) (lower r hr) hdr
    right
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨r, hr, p, hp, hlt, hmr, hm, hvr 1 hdr, hv 1 hd⟩
    · exact ⟨p, hp, r, hr, hgt, hm, hmr, hv 1 hd, hvr 1 hdr⟩
  · have hc := (Nat.prime_five.coprime_iff_not_dvd.mpr hr).pow_left 2
    exact Or.inl ⟨p, hp, hm, hv 2 (hc.dvd_of_dvd_mul_right h5)⟩

-- A single length divisible by 25 costs p^12. Otherwise even the two
-- smallest possible suppliers cost (11*31)^2, or (31*41)^2 if 11 divides v.
set_option maxHeartbeats 850000 in
private lemma lower101 {u v : ℕ} (hu : Odd u) (h3 : ¬ 3 ∣ u)
    (hc : Nat.Coprime u v) (h5 : 25 ∣ sigma 1 (u^2)) :
    (if 11 ∣ v then (31*41)^2 else (11*31)^2) ≤ u := by
  have small : ∀ x : Fin 41, x.val.Prime → x.val%5=1 → x.val=11 ∨ x.val=31 := by decide +kernel
  have classify {p : ℕ} (hp : p ∈ u.primeFactors) (hm : p%5=1) : p=11 ∨ p=31 ∨ 41 ≤ p := by
    by_cases h : p < 41
    · exact (small ⟨p,h⟩ (Nat.prime_of_mem_primeFactors hp) hm).imp_right Or.inl
    omega
  rcases pair101 hu h3 h5 with ⟨p,hp,hm,hL⟩|⟨p,hp,r,hr,hlt,hm,hm',hL,hL'⟩
  · have hlo : 11 ≤ p := by have := classify hp hm; omega
    have hd : p^12 ∣ u := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hu.pos.ne').mpr (by omega)
    have hz := (Nat.pow_le_pow_left hlo 12).trans (Nat.le_of_dvd hu.pos hd)
    split <;> omega
  have pp := Nat.prime_of_mem_primeFactors hp
  have pr := Nat.prime_of_mem_primeFactors hr
  have hd : p^2 ∣ u := (pp.pow_dvd_iff_le_factorization hu.pos.ne').mpr (by omega)
  have hd' : r^2 ∣ u := (pr.pow_dvd_iff_le_factorization hu.pos.ne').mpr (by omega)
  have hh := Nat.le_of_dvd hu.pos (((Nat.coprime_primes pp pr).mpr hlt.ne).pow 2 2 |>.mul_dvd_of_dvd_of_dvd hd hd')
  rw [← mul_pow] at hh
  have hcl := classify hp hm
  have hcl' := classify hr hm'
  apply le_trans _ hh
  split
  · next hv =>
      have hne : p ≠ 11 := by
        rintro rfl
        exact pp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hv)
      exact Nat.pow_le_pow_left (Nat.mul_le_mul (by omega : 31 ≤ p) (by omega : 41 ≤ r)) 2
  · exact Nat.pow_le_pow_left (Nat.mul_le_mul (by omega : 11 ≤ p) (by omega : 31 ≤ r)) 2

-- Apply the divisor bound of @YevhenDiachenko0 (A348033, #76479) to 1, 25 and 75.
set_option maxHeartbeats 850000 in
private lemma no_three101 {A B C : ℕ} (ha : 0 < A) (hb : 0 < B) (h5 : 25 ∣ B)
    (h1 : sigma 1 A = B) (h2 : sigma 1 B = C) (h3 : sigma 1 (B * C) = 2 * A * B) :
    ¬ 3 ∣ C := by
  intro hC
  have hAB := OMA.R_oeis_a348033_R1.sigma_mul_le_of_dvd (one_dvd A) ha
  rw [ArithmeticFunction.sigma_one, h1, mul_one, one_mul] at hAB
  have h25 : sigma 1 25 = 31 := by
    rw [OMA.R_oeis_a348033_R1.sigma_one_eq_sum]
    decide
  have hBC := OMA.R_oeis_a348033_R1.sigma_mul_le_of_dvd h5 hb
  rw [h25, h2] at hBC
  have hc : 0 < C := by omega
  have h75 : sigma 1 75 = 124 := by
    rw [OMA.R_oeis_a348033_R1.sigma_one_eq_sum]
    decide
  have hd : 75 ∣ B * C := mul_dvd_mul h5 hC
  have h := OMA.R_oeis_a348033_R1.sigma_mul_le_of_dvd hd (Nat.mul_pos hb hc)
  rw [h75, h3, mul_assoc B, ← mul_assoc 75, mul_comm B] at h
  have hCA := Nat.le_of_mul_le_mul_right h hb
  omega

-- Both n and σ(n) contain 55² when 11 divides v. Already
-- (4123/3025)² * (14/13) > 2, excluding any extra prime ≤ 13.
set_option maxHeartbeats 850000 in
private lemma shared101 {n M r : ℕ} (hn : 0<n) (hm : 0<M) (h1 : sigma 1 n = M)
    (h2 : sigma 1 M = 2*n) (ha : 3025 ∣ n) (hb : 3025 ∣ M)
    (hr : r.Prime) (hc : Nat.Coprime 3025 r) (hd : r ∣ n*M) : 13 < r := by
  have hs : sigma 1 3025 = 4123 := by
    rw [show (3025:ℕ)=25*121 by rfl,isMultiplicative_sigma.map_mul_of_coprime
      (by decide : Nat.Coprime 25 121),OMA.R_oeis_a348033_R1.sigma_one_eq_sum,
      OMA.R_oeis_a348033_R1.sigma_one_eq_sum]
    decide +kernel
  have hs' : sigma 1 (3025*r) = 4123*(r+1) := by
    have hprime : sigma 1 r = r+1 := by
      simpa [sum_range_succ,add_comm] using (sigma_one_apply_prime_pow hr (i := 1))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,hs,hprime]
  have hmul : 4123*4123*(r+1) ≤ 2*3025*3025*r := by
    have test (a b : ℕ) (a' : a ∣ n) (b' : b ∣ M) :
        sigma 1 a * sigma 1 b ≤ 2*a*b := by
      have h := Nat.mul_le_mul (OMA.R_oeis_a348033_R1.sigma_mul_le_of_dvd a' hn)
        (OMA.R_oeis_a348033_R1.sigma_mul_le_of_dvd b' hm)
      rw [h1,h2] at h
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hn hm)
      convert h using 1 <;> ring
    rcases hr.dvd_mul.mp hd with h|h
    · have he := test _ _ (hc.mul_dvd_of_dvd_of_dvd ha h) hb
      rw [hs',hs] at he
      nlinarith only [he]
    · have he := test _ _ ha (hc.mul_dvd_of_dvd_of_dvd hb h)
      rw [hs',hs] at he
      nlinarith only [he]
  omega

set_option maxHeartbeats 850000 in
private lemma three_length101 {v : ℕ} (hv : 0<v) (h11 : 11 ∣ v)
    (h7 : ¬7 ∣ sigma 1 (v^2)) : ¬3 ∣ 2*v.factorization 11+1 := by
  rintro ⟨t,ht⟩
  have hmul (k : ℕ) : 7 ∣ ∑ i ∈ range (3*k), 11^i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_add]
      refine dvd_add ih ?_
      simp only [pow_add, ← mul_sum]
      exact dvd_mul_of_dvd_right (by decide : 7 ∣ ∑ i ∈ range 3, 11^i) _
  apply h7
  have hmem := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by decide,h11,hv.ne'⟩
  rw [sigma_one_apply,Nat.sum_divisors (pow_ne_zero 2 hv.ne')]
  have hmem' : 11 ∈ (v^2).primeFactors := by
    rw [Nat.primeFactors_pow v (by decide : 2 ≠ 0)]; exact hmem
  refine dvd_trans ?_ (dvd_prod_of_mem (fun p => ∑ i ∈ range ((v^2).factorization p+1),p^i) hmem')
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,ht]
  exact hmul t

set_option maxHeartbeats 850000 in
private lemma euler101 {v w q : ℕ} (hv : 0 < v) (hw : 0 < w) (hp : q.Prime)
    (hq : q % 4 = 1) (h3 : ¬3 ∣ q * w ^ 2) (hs : ¬3 ∣ sigma 1 (v ^ 2 * (q * w ^ 2))) :
    q % 12 = 1 ∧ (q * w ^ 2) % 3 = 1 ∧ q + 1 ∣ sigma 1 (v ^ 2 * (q * w ^ 2)) := by
  have hd : q + 1 ∣ sigma 1 (v ^ 2 * (q * w ^ 2)) := by
    obtain ⟨e, n, hn, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.mul_pos hv hw).ne' q hp.ne_one
    have hc := (hp.coprime_iff_not_dvd.mpr hn).pow (e * 2 + 1) 2
    have hprod : v ^ 2 * (q * w ^ 2) = q ^ (e * 2 + 1) * n ^ 2 := by
      calc
        _ = q * (v * w) ^ 2 := by ring
        _ = _ := by rw [he, mul_pow, pow_succ q (e * 2), pow_mul]; ring
    rw [hprod, isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply_prime_pow hp]
    apply dvd_mul_of_dvd_left
    have pairs (k : ℕ) : q + 1 ∣ ∑ i ∈ range (k * 2), q ^ i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, sum_range_succ, sum_range_succ, add_assoc, pow_succ,
          ← mul_one_add, add_comm 1 q]
        exact dvd_add ih (dvd_mul_left _ _)
    rw [show e * 2 + 1 + 1 = (e + 1) * 2 by omega]
    exact pairs (e + 1)
  have hnq : ¬3 ∣ q := fun h => h3 (dvd_mul_of_dvd_left h _)
  have hns : ¬3 ∣ q + 1 := fun h => hs (h.trans hd)
  have hnw : ¬3 ∣ w := fun h => h3 (dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) _)
  have hq3 : q % 3 = 1 := by omega
  refine ⟨by omega, ?_, hd⟩
  rw [Nat.mul_mod, Nat.pow_mod, hq3]
  rcases show w % 3 = 1 ∨ w % 3 = 2 by omega with h | h <;> rw [h]

-- Each test has just one input v. The final quotient determines u, so
-- the lower bound and the forward sigma test can both be checked directly.
-- If 11 divides v, every other prime besides 5 and 11 exceeds 13.
def H1 : Prop :=
  ∀ v : ℕ, Odd v → 55 ∣ v → ¬3 ∣ 2*v.factorization 11+1 →
    let B := v^2
    let C := sigma 1 B
    let M := B*C
    let u := Nat.sqrt (sigma 1 M / (2*B))
    let n := u^2*B
    let k := n.primeFactors.card+M.primeFactors.card
    (∀ r ∈ (n*M).primeFactors, r ≠ 5 → r ≠ 11 → 13 < r) →
    (31*41)^2 ≤ u → C%3=1 → 2*(n*M) ≤ (2*k+1)^(2^(k*2)) →
    (5^B.factorization 5)^5 ≤ B →
    Odd u → u.Coprime v → sigma 1 (u^2)=B → sigma 1 M=2*n → False

-- The other branch excludes 11 from v, and retains the two possible
-- patterns by which the prime powers in u supply the factor 25 of B.
def H2 : Prop :=
  ∀ v : ℕ, Odd v → 5 ∣ v → ¬11 ∣ v → ¬3 ∣ v → ¬7 ∣ v →
    let B := v^2
    let C := sigma 1 B
    let M := B*C
    let u := Nat.sqrt (sigma 1 M / (2*B))
    let n := u^2*B
    let k := n.primeFactors.card+M.primeFactors.card
    (11*31)^2 ≤ u → C%3=1 → 2*(n*M) ≤ (2*k+1)^(2^(k*2)) →
    (5^B.factorization 5)^5 ≤ B →
    ((∃ p ∈ u.primeFactors, p%5=1 ∧ 25 ∣ 2*u.factorization p+1) ∨
      (∃ p ∈ u.primeFactors, ∃ r ∈ u.primeFactors, p<r ∧ p%5=1 ∧ r%5=1 ∧
        5 ∣ 2*u.factorization p+1 ∧ 5 ∣ 2*u.factorization r+1)) →
    Odd u → u.Coprime v → ¬3 ∣ u → sigma 1 (u^2)=B → sigma 1 M=2*n → False

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_oeis_a348033_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ u v _ huo hvo hc hs _ h5 h3u h3v h35 _ hE heq
  let B := v^2
  let C := sigma 1 B
  let M := B*C
  let n := u^2*B
  have hB : Odd B := hvo.pow
  have hn : Odd n := huo.pow.mul hB
  have hv25 : 25 ∣ B := pow_dvd_pow_of_dvd h5 2
  have h3 : ¬ 3 ∣ C := no_three101 (pow_pos huo.pos 2) hB.pos hv25 hs rfl heq
  obtain ⟨q,w,hq,h4,hw⟩ := hE
  have hC : Odd C := by
    unfold C B
    rw [sigma_one_apply,Nat.sum_divisors hB.pos.ne']
    rw [← Nat.coprime_two_left,Nat.coprime_prod_right_iff]
    intro p hp
    rw [Nat.coprime_two_left, super_geom_odd (hB.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)),
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact even_two.mul_right _
  have hM : Odd M := hB.mul hC
  have ht : sigma 1 M = 2*n := by unfold n;rw [← mul_assoc];exact heq
  have hsn : sigma 1 n = M := by
    rw [show n=u^2*B from rfl,isMultiplicative_sigma.map_mul_of_coprime (hc.pow 2 2),hs]
  have h3n : ¬3 ∣ n := by
    rw [show n=(u*v)^2 by unfold n B;ring]
    exact fun d => (Nat.prime_three.dvd_mul.mp (Nat.prime_three.dvd_of_dvd_pow d)).elim h3u h3v
  have h3M : ¬3 ∣ sigma 1 M := by
    rw [ht];exact fun h => (Nat.prime_three.dvd_mul.mp h).elim (by decide) h3n
  have hwpos : 0 < w := by
    by_contra! h
    have hh : 0 < q*w^2 := hw ▸ hC.pos
    simp [show w=0 by omega] at hh
  have hC3 : C%3=1 := by
    have hq' : C = q*w^2 := hw
    rw [hq']
    exact (euler101 hvo.pos hwpos hq h4 (hq' ▸ h3)
      (show ¬3 ∣ sigma 1 (B*(q*w^2)) by rw [← hq'];exact h3M)).2.1
  have hj := joint_size hn hM hsn ht
  have hf : (5^B.factorization 5)^5 ≤ B := by
    rw [show B=sigma 1 (u^2) from hs.symm]
    apply part_of_square huo.pow (hs.symm ▸ hB) (fun h => h3u (Nat.prime_three.dvd_of_dvd_pow h))
    exact fun _ _ h o _ e => geom_fifth h o e
  have hu : Nat.sqrt (sigma 1 M / (2*B)) = u := by
    rw [ht,show 2*n = u^2*(2*B) by unfold n;ring,Nat.mul_div_cancel _ (Nat.mul_pos (by decide) hB.pos),sq,Nat.sqrt_eq]
  have h25 : 25 ∣ sigma 1 (u^2) := hs.symm ▸ hv25
  have hlow := lower101 huo h3u hc h25
  by_cases h11 : 11 ∣ v
  · have h55 : 55 ∣ v := (show Nat.Coprime 5 11 by decide).mul_dvd_of_dvd_of_dvd h5 h11
    have hd : 3025 ∣ B := pow_dvd_pow_of_dvd h55 2
    have hcut {r : ℕ} := shared101 (r:=r) hn.pos hM.pos hsn ht (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left hd _)
    have h7 : ¬7 ∣ C := fun h => (by decide : ¬13 < 7) (hcut (r:=7) (by decide) (by decide)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _))
    have hl := three_length101 hvo.pos h11 h7
    have hr (r : ℕ) (hr : r ∈ (n*M).primeFactors) (h5' : r≠5) (h11' : r≠11) : 13 < r := by
      have hp := Nat.prime_of_mem_primeFactors hr
      refine hcut hp (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ?_)) (Nat.dvd_of_mem_primeFactors hr)
      rw [show 3025=(5*11)^2 by decide]
      intro h
      rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow h) with h|h
      · exact h5' ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
      exact h11' ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
    rw [if_pos h11] at hlow
    have test := h₁ v hvo h55 hl
    dsimp only at test
    unfold M C B at hu
    rw [hu] at test
    exact test hr hlow hC3 hj hf huo hc hs ht
  · have h7 : ¬7 ∣ v := fun h => h35 ((show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd h5 h)
    rw [if_neg h11] at hlow
    have test := h₂ v hvo h5 h11 h3v h7
    dsimp only at test
    unfold M C B at hu
    rw [hu] at test
    exact test hlow hC3 hj hf (pair101 huo h3u h25) huo hc h3u hs ht

end OMA.R_oeis_a348033_R1_H2_R1_H1_R1_H2_R1

