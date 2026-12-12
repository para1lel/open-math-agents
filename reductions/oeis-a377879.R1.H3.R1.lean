import OMAReductions.R_oeis_a377879_R1

/-!
# Quasiperfect squares: complementary factors and recovery at a distinguished prime

Credit: @para1lel. Parent @cgaray (#126388). The norm restriction is due to
Cattaneo (1951). For restrictions on geometric sum lengths see Tomohiro Yamada,
Quasiperfect numbers with the same exponent, arXiv:1610.01063, Theorem 1.1.
See also @green-notes on QuasiperfectNumbers.exists_quasiperfect.R1.
The bounds and recovery adapt our almost-perfect calculations (#271453, #271565).

Remove a whole prime power r^b from a quasiperfect number m², leaving t².
Set B=2t², D=B−σ(t²). The same remainder h=B−Dr gives both identities

  h (1+r+...+r^(b−1)) = D+1,      h (1+r+...+r^b) = B+r.

Thus h is positive and less than D. Division of B by D determines r, and
division of D+1 by h recovers r^b. In particular there is at most one
completion by a single prime power for each residual square. If 3 divides m,
remove 3 itself. The norm restriction gives h ≥ 5 and 7·3^b < B. Otherwise
remove a prime contributing 3 to σ(m²). Then r²+r+1 divides B+r.
An adaptive product bound makes each test finite at fixed support size.
Both uniform exclusions remain open.
-/
namespace OMA.R_oeis_a377879_R1_H3_R1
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


private lemma local_approx {p e U : ℕ} (hp : p.Prime) (ho : Odd p)
    (hs : Odd (sigma 1 (p^e))) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ Odd y ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,he⟩ := mc_block_ratio (i := e) hp
  split_ifs with h h' h''
  · refine ⟨p^e,_,hsp,ha,hs,Nat.le_mul_of_pos_left _ hp0,?_⟩
    rw [sub_self,abs_zero]; positivity
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,ho,by simp,?_⟩
    rw [abs_sub_comm,he,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast (le_of_not_ge h').trans (Nat.le_mul_of_pos_left _ hp0)
  · refine ⟨p^e,_,hsp,ha,hs,by simp,?_⟩
    rw [sub_self,abs_zero]; positivity
  · refine ⟨1,1,Nat.one_pos,le_rfl,odd_one,by simp,?_⟩
    have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [he,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h))

private lemma joint_approx {m U : ℕ} (hm : 0 < m) (ho : Odd m) (hs : Odd (sigma 1 m))
    (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ Odd Y ∧ Y ≤ ∏ p ∈ m.primeFactors,
      (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Odd Y ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by simp⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hodd : Odd (sigma 1 (p^m.factorization p)) := by
        apply hs.of_dvd_nat
        rw [← hsprod]
        exact dvd_prod_of_mem (fun q => sigma 1 (q^m.factorization q)) hp
      obtain ⟨x,y,hy,hxy,hy',hdy,he⟩ := local_approx hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) hodd hu
      obtain ⟨X,Y,hY,hXY,hY',hdY,hE⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,hy'.mul hY',?_,?_⟩
      · rw [prod_insert hps]; exact Nat.mul_le_mul hdy hdY
      · simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
          Nat.cast_add,Nat.cast_one,add_div]
        obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
        rw [add_comm]
        exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
          (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) he hE
  have h := hall m.primeFactors (Subset.refl _)
  have hmp : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  rw [hmp,hsprod] at h
  obtain ⟨X,Y,hy,_,hyo,hd,he⟩ := h
  exact ⟨X,Y,hy,hyo,hd,he⟩

private lemma separate_odd {q X Y s m S U : ℕ} (ho : Odd q) (hyo : Odd Y)
    (hy : 0 < Y) (hu : 0 < U) (hs : U ≤ S) (he : q*S=(q+1)*m+1)
    (herr : |(X:ℚ)/Y-(m:ℚ)/S| ≤ (s:ℚ)/U) (hden : ((q+1)*s+1)*Y < U) : False := by
  have hs' := hu.trans_le hs
  have he' : (q:ℚ)*S=(q+1:ℚ)*m+1 := by exact_mod_cast he
  have hsmall : |((q:ℚ)+1)*X-q*Y| < 1 := by
    rw [show ((q:ℚ)+1)*X-q*Y = (((q:ℚ)+1)*((X:ℚ)/Y-(m:ℚ)/S)+ -(1/S))*Y by
      field_simp;linear_combination -Y*he', abs_mul, abs_of_pos (by exact_mod_cast hy : (0:ℚ)<Y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity))
    rw [abs_mul,abs_of_pos (show (0:ℚ)<q+1 by positivity),abs_neg,abs_of_pos (by positivity : (0:ℚ)<1/S)]
    have hi : (1:ℚ)/S ≤ 1/U := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hs)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left herr (by positivity)) hi) (by positivity))
    rw [← mul_div_assoc,← add_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast hden
  obtain ⟨hl,hr⟩ := abs_lt.mp hsmall
  have h₁ : (q+1)*X < q*Y+1 := by exact_mod_cast (show ((q:ℚ)+1)*X < q*Y+1 by linarith)
  have h₂ : q*Y < (q+1)*X+1 := by exact_mod_cast (show (q:ℚ)*Y < (q+1)*X+1 by linarith)
  have heq : (q+1)*X=q*Y := by omega
  exact (Nat.not_even_iff_odd.mpr (ho.mul hyo)) (heq ▸ ho.add_one.mul_right X)

private lemma finite_support {q m : ℕ} (hq : Odd q) (hm : 0 < m) (ho : Odd m)
    (he : q*sigma 1 m=(q+1)*m+1) :
    m < ((q+1)*m.primeFactors.card+2)^(2^(m.primeFactors.card*2)) := by
  let A := (q+1)*m.primeFactors.card+2
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold w A _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card = 2 by decide] at hmax
  have hu : 0 < U := lt_of_lt_of_le (by unfold A;positivity) hU
  have hs : Odd (sigma 1 m) := by
    have ht : Odd (q*sigma 1 m) := he.symm ▸ (hq.add_one.mul_right m).add_one
    rw [Nat.odd_iff] at ht
    rw [Nat.odd_iff] at hq ⊢
    rw [Nat.mul_mod,hq,one_mul] at ht
    omega
  obtain ⟨X,Y,hy,hyo,hd,herr⟩ := joint_approx hm ho hs hu
  have hden : ((q+1)*m.primeFactors.card+1)*Y < U := by
    rw [mul_one,prod_product] at hprod
    simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
    apply lt_of_lt_of_le _ hprod
    rw [show A = (q+1)*m.primeFactors.card+1+1 by unfold A;omega]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hy)
    apply Nat.mul_le_mul_left
    apply hd.trans
    exact le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))
  apply lt_of_lt_of_le _ hmax
  by_contra! h
  have hms : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩)
  exact separate_odd hq hyo hy hu (h.trans hms) he herr hden

private lemma remove_block {x r : ℕ} (hx : 1 < x) (ho : Odd x) (hr : r ∈ x.primeFactors) :
    ∃ t j : ℕ, 0 < t ∧ Odd t ∧ 0 < j ∧ x=t*r^j ∧ j=x.factorization r ∧
      (t^2).Coprime (r^(j*2)) ∧ x^2=t^2*r^(j*2) := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  let t := ordCompl[r] x
  let j := x.factorization r
  have ht : 0 < t := Nat.ordCompl_pos r (by omega)
  have hxt : t ∣ x := Nat.ordCompl_dvd x r
  have hco : t.Coprime r := (Nat.coprime_ordCompl hp hx.ne_zero).symm
  have hj : 0 < j := by
    by_contra! h
    have he : r^j*t=x := Nat.ordProj_mul_ordCompl_eq_self x r
    rw [show j=0 by omega,pow_zero,one_mul] at he
    exact hp.coprime_iff_not_dvd.mp hco.symm (he.symm ▸ hd)
  refine ⟨t,j,ht,ho.of_dvd_nat hxt,hj,?_,rfl,(hco.pow_left _).pow_right _,?_⟩
  · rw [mul_comm];exact (Nat.ordProj_mul_ordCompl_eq_self x r).symm
  · have he : r^j*t=x := Nat.ordProj_mul_ordCompl_eq_self x r
    rw [pow_mul,← mul_pow,mul_comm t,he]
private lemma unpack {t r b m : ℕ} (hr : r.Prime) (hb : 2 ≤ b) (hc : (t^2).Coprime (r^b))
    (ht : 0 < t) (he : m^2=t^2*r^b) :
    m.primeFactors = insert r t.primeFactors ∧ r ∉ t.primeFactors ∧
      m.primeFactors.card=t.primeFactors.card+1 ∧ (m^2).primeFactors=m.primeFactors := by
  have hnot : r ∉ t.primeFactors := by
    intro h
    have h₁ := dvd_pow (Nat.dvd_of_mem_primeFactors h) (show 2 ≠ 0 by decide)
    have h₂ := dvd_pow_self r (show b ≠ 0 by omega)
    exact hr.not_dvd_one (by simpa [hc.gcd_eq_one] using Nat.dvd_gcd h₁ h₂)
  have hh : (m^2).primeFactors=m.primeFactors := Nat.primeFactors_pow m (by decide)
  have h : m.primeFactors=insert r t.primeFactors := by
    rw [← hh,he,Nat.primeFactors_mul (by positivity) (pow_ne_zero _ hr.ne_zero),
      Nat.primeFactors_pow t (by decide),Nat.primeFactors_pow r (by omega),Nat.Prime.primeFactors hr,
      union_comm,singleton_union]
  exact ⟨h,hnot,by rw [h,card_insert_of_notMem hnot],hh⟩

/-- The identity works with any removed block. The quotient B/D identifies
its prime and a second division determines the entire prime power. -/
private lemma recover_block {A B r b : ℕ} (hr : 3 ≤ r) (hb : 2 ≤ b) (ha : 0 < A)
    (he : A*(∑ i ∈ range (b+1), r^i) = B*r^b+1) :
    let D := B-A
    let h := B-D*r
    1 < D ∧ 0 < h ∧ h < D ∧ B/D = r ∧ D+1 = h*(∑ i ∈ range b, r^i) ∧
    r^b = (D+1)/h*(r-1)+1 ∧ r^b < B := by
  let T := ∑ i ∈ range b, r^i
  have hT : 1+r ≤ T := by
    have hw := sum_le_sum_of_subset (f := fun i => r^i) (range_mono hb)
    simpa [sum_range_succ,T] using hw
  have hg : T*(r-1)+1 = r^b := by
    simpa only [show r-1+1=r by omega] using geom_sum_mul_add (r-1) b
  have hg' : T*r+1 = r^b+T := by
    rw [Nat.mul_sub,mul_one] at hg
    have := Nat.mul_le_mul_left T (show 1 ≤ r by omega)
    omega
  rw [sum_range_succ] at he
  change A*(T+r^b) = _ at he
  have hAB : A < B := by
    by_contra! h
    have := Nat.mul_le_mul_right (r^b) h
    have h₁ := Nat.le_mul_of_pos_left T ha
    rw [mul_add] at he
    omega
  let D := B-A
  have eD : D+A=B := by unfold D;omega
  have eT : D*r*T+(D+1)=B*T := by
    nlinarith only [he,congrArg (D*·) hg',congrArg (·*r^b) eD,congrArg (·*T) eD]
  have hlt : D*r < B := by
    by_contra! h
    have := Nat.mul_le_mul_right T h
    omega
  let H := B-D*r
  have hH : H+D*r = B := by unfold H;omega
  have hx : D+1=H*T := by
    have h := congrArg (·*T) hH
    rw [add_mul] at h
    omega
  have hp : 0 < H := by omega
  have hsmall : H < D := by nlinarith only [hx,show 4 ≤ T by omega,hp]
  refine ⟨by omega,hp,hsmall,?_,hx,?_,?_⟩
  · exact Nat.div_eq_of_lt_le (by nlinarith only [hlt]) (by nlinarith only [hH,hsmall])
  · change r^b = (D+1)/H*(r-1)+1
    rw [hx, Nat.mul_div_cancel_left _ hp, hg]
  · have ht : T ≤ D+1 := hx.symm ▸ Nat.le_mul_of_pos_left T hp
    have hh := Nat.mul_le_mul_right r ht
    rw [add_mul,one_mul] at hh
    omega

/-- Complementary product identity, with the very same remainder h. -/
private lemma companion {B D h r b : ℕ}
    (hh : h+D*r=B) (ht : D+1=h*(∑ i ∈ range b, r^i)) :
    h*(∑ i ∈ range (b+1), r^i)=B+r := by
  rw [sum_range_succ']
  simp only [pow_succ,← sum_mul,pow_zero]
  nlinarith only [hh,congrArg (·*r) ht]

private lemma tight_three {t h b : ℕ} (ho : Odd t) (hb : 4 ≤ b)
    (he : h*(∑ i ∈ range (b+1), 3^i)=2*t^2+3)
    (hf : (∑ i ∈ range (b+1), 3^i) % 8 = 1 ∨ (∑ i ∈ range (b+1), 3^i) % 8 = 3) :
    5 ≤ h ∧ 7*3^b < 2*t^2 := by
  have ht : 2*t^2+3 ≡ 5 [MOD 8] := by
    rw [Nat.odd_iff] at ho
    unfold Nat.ModEq
    rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
    have hc : ∀ n : Fin 8, n.val%2=1 → (2%8*(n.val^2%8)%8+3%8)%8=5%8 := by decide
    exact hc ⟨t%8,by omega⟩ (by simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)];omega)
  have h5 : 5 ≤ h := by
    rw [← he] at ht
    unfold Nat.ModEq at ht
    rw [Nat.mul_mod] at ht
    rcases hf with hf|hf <;> rw [hf] at ht <;> omega
  have hg := geom_sum_mul_add 2 (b+1)
  change (∑ i ∈ range (b+1), 3^i)*2 + 1 = 3^(b+1) at hg
  rw [pow_succ] at hg
  have hbig : 3^4 ≤ 3^b := Nat.pow_le_pow_right (by decide) hb
  have hh := Nat.mul_le_mul_right (∑ i ∈ range (b+1), 3^i) h5
  exact ⟨h5,by omega⟩

private lemma cubic_dvd {r B h b : ℕ} (hl : 3 ∣ b+1)
    (he : h*(∑ i ∈ range (b+1), r^i)=B+r) : r^2+r+1 ∣ B+r := by
  rw [← he]
  apply dvd_mul_of_dvd_right
  obtain ⟨k,hk⟩ := hl
  rw [hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add]
    simp_rw [pow_add]
    rw [← mul_sum,show (∑ i ∈ range 3, r^i) = r^2+r+1 by simp [sum_range_succ];ring]
    exact dvd_add ih (dvd_mul_left _ _)

private lemma prime_three {m : ℕ} (hm : 0 < m) (he : sigma 1 (m^2)=2*m^2+1)
    (hn : ¬ 3 ∣ m) : ∃ p ∈ m.primeFactors, p%3=1 ∧ 3 ∣ 2*m.factorization p+1 := by
  have hs (x : ℕ) (h : ¬ 3 ∣ x) : x^2 ≡ 1 [MOD 3] := by
    rw [Nat.dvd_iff_mod_eq_zero] at h
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    rcases (show x%3=1 ∨ x%3=2 by omega) with hx | hx <;> rw [hx]
  have hd : 3 ∣ sigma 1 (m^2) := by
    rw [he, ← Nat.modEq_zero_iff_dvd]
    exact ((hs m hn).mul_left 2).add_right 1
  rw [IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma
    (pow_ne_zero 2 hm.ne'), Finsupp.prod, Nat.support_factorization,
    Nat.primeFactors_pow _ (by decide : 2 ≠ 0), Nat.factorization_pow,
    (Nat.prime_iff.mp Nat.prime_three).dvd_finsetProd_iff] at hd
  obtain ⟨p, hp, h3⟩ := hd
  change 3 ∣ sigma 1 (p^(2*m.factorization p)) at h3
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [sigma_one_apply_prime_pow hpp] at h3
  have hp1 : p ≡ 1 [MOD 3] := by
    have hp2 := hs p (fun h => hn (h.trans (Nat.dvd_of_mem_primeFactors hp)))
    have hpow : p^(2*m.factorization p+1) ≡ p [MOD 3] := by
      rw [pow_succ, pow_mul]
      simpa only [one_pow, one_mul] using (hp2.pow (m.factorization p)).mul_right p
    have hg := geom_sum_mul_add (p-1) (2*m.factorization p+1)
    rw [Nat.sub_add_cancel (show 1 ≤ p from hpp.pos)] at hg
    apply hpow.symm.trans
    rw [← hg]
    simpa only [zero_mul, zero_add] using
      ((Nat.modEq_zero_iff_dvd.mpr h3).mul_right (p-1)).add_right 1
  have hsum : (∑ i ∈ range (2*m.factorization p+1), p^i) ≡ 2*m.factorization p+1 [MOD 3] := by
    simpa using Nat.ModEq.sum (s := range (2*m.factorization p+1)) (fun i _ => hp1.pow i)
  exact ⟨p, hp, hp1, Nat.modEq_zero_iff_dvd.mp (hsum.symm.trans (Nat.modEq_zero_iff_dvd.mpr h3))⟩

private lemma no_three {m : ℕ} (hm : 0 < m) (he : sigma 1 (m^2)=2*m^2+1)
    (hn : 3 ∣ m) : ∀ p ∈ m.primeFactors, p%3=1 → ¬ 3 ∣ 2*m.factorization p+1 := by
  intro p hp h1 h3
  have hlocal : sigma 1 (p^(2*m.factorization p)) ∣ sigma 1 (m^2) := by
    rw [IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma
      (pow_ne_zero 2 hm.ne'), Finsupp.prod, Nat.support_factorization,
      Nat.primeFactors_pow _ (by decide : 2 ≠ 0), Nat.factorization_pow]
    exact dvd_prod_of_mem _ hp
  rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp), he] at hlocal
  have hp1 : p ≡ 1 [MOD 3] := h1
  have hsum : (∑ i ∈ range (2*m.factorization p+1), p^i) ≡ 2*m.factorization p+1 [MOD 3] := by
    simpa using Nat.ModEq.sum (s := range (2*m.factorization p+1)) (fun i _ => hp1.pow i)
  have hd := (Nat.modEq_zero_iff_dvd.mp (hsum.trans (Nat.modEq_zero_iff_dvd.mpr h3))).trans hlocal
  have h : 3 ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hn (by decide : 2 ≠ 0)) 2)).mp hd
  exact (by decide : ¬ (3 : ℕ) ∣ 1) h

private lemma sigma_prime_filter {m q : ℕ} (he : sigma 1 (m^2) = 2*m^2+1)
    (hq : q.Prime) (hd : q ∣ sigma 1 (m^2)) : q % 8 = 1 ∨ q % 8 = 3 := by
  have hs := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have h := congrArg (Nat.cast : ℕ → ZMod q) he
  rw [hs, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one] at h
  have hq2 : q ≠ 2 := by
    rintro rfl
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add] at h
    exact zero_ne_one h
  have : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_neg_two_iff hq2).mp
  exact ⟨2 * m, by linear_combination 2 * h⟩

private lemma sigma_divisor_filter {m d : ℕ} (he : sigma 1 (m^2) = 2*m^2+1)
    (hd : d ∣ sigma 1 (m^2)) : d % 8 = 1 ∨ d % 8 = 3 := by
  induction d using Nat.recOnMul with
  | zero =>
    have h := sigma_prime_filter he Nat.prime_two ((dvd_zero _).trans hd)
    norm_num at h
  | one => exact .inl rfl
  | prime q hq => exact sigma_prime_filter he hq hd
  | mul x y hx hy =>
    rw [Nat.mul_mod]
    rcases hx ((dvd_mul_right _ _).trans hd) with h | h <;>
      rcases hy ((dvd_mul_left _ _).trans hd) with h' | h' <;> norm_num [h, h']

private lemma geom_filter {m p l : ℕ} (hm : 0 < m) (he : sigma 1 (m^2) = 2*m^2+1)
    (hp : p ∈ m.primeFactors) (hl : l ∣ 2*m.factorization p+1) :
    (∑ i ∈ range l, p^i) % 8 = 1 ∨ (∑ i ∈ range l, p^i) % 8 = 3 := by
  have hlocal : sigma 1 (p^(2*m.factorization p)) ∣ sigma 1 (m^2) := by
    rw [IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma
      (pow_ne_zero 2 hm.ne'), Finsupp.prod, Nat.support_factorization,
      Nat.primeFactors_pow _ (by decide : 2 ≠ 0), Nat.factorization_pow]
    exact dvd_prod_of_mem _ hp
  rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)] at hlocal
  apply sigma_divisor_filter he
  refine dvd_trans ?_ hlocal
  obtain ⟨k, hk⟩ := hl
  rw [hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp_rw [pow_add]
    rw [← mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

private lemma geom_odd_mod_eight {p : ℕ} (hp : Odd p) (k : ℕ) :
    (∑ i ∈ range (2*k+1), p^i) ≡ 1+k*(1+p) [MOD 8] := by
  have hs : p^2 ≡ 1 [MOD 8] := by
    rw [Nat.odd_iff] at hp
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    have h : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
    rcases h with h | h | h | h <;> rw [h]
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, geom_sum_succ, geom_sum_succ]
    calc
      _ = p^2 * (∑ i ∈ range (2*k+1), p^i) + (1+p) := by ring
      _ ≡ 1 * (1+k*(1+p)) + (1+p) [MOD 8] := (hs.mul ih).add_right _
      _ = _ := by ring

private lemma length_filter {m : ℕ} (hm : 0 < m) (ho : Odd m)
    (he : sigma 1 (m^2) = 2*m^2+1) :
    ∀ p ∈ m.primeFactors, ∀ l : ℕ, l ∣ 2*m.factorization p+1 →
      (p%8=1 → l%8=1 ∨ l%8=3) ∧ (p%8=3 → l%4=1) ∧
      (p%8=5 → l%8=1 ∨ l%8=7) ∧ (3 ∣ l → p%8=1 ∨ p%8=7) := by
  intro p hp l hl
  have hop := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, rfl⟩ := Odd.of_dvd_nat (show Odd (2*m.factorization p+1) from ⟨_, rfl⟩) hl
  have hc := geom_filter hm he hp hl
  have hmod : p ≡ p%8 [MOD 8] := (Nat.mod_mod p 8).symm
  have h8 := (geom_odd_mod_eight hop k).trans (((hmod.add_left 1).mul_left k).add_left 1)
  unfold Nat.ModEq at h8
  rw [h8] at hc
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h3 => ?_⟩
  · rw [h] at hc
    omega
  · rw [h] at hc
    omega
  · rw [h] at hc
    omega
  · have ht := geom_filter hm he hp (h3.trans hl)
    have ht8 : (∑ i ∈ range 3, p^i) % 8 = (1+1*(1+p)) % 8 := geom_odd_mod_eight hop 1
    rw [ht8] at ht
    omega

/-- A completion by a power of three. -/
def H1 : Prop := ∀ t : ℕ, 1 < t → Odd t → ¬ 3 ∣ t →
  let k := t.primeFactors.card+1
  let B := 2*t^2
  let D := B-sigma 1 (t^2)
  let h := B-D*3
  let V := (D+1)/h*2+1
  let b := Nat.log 3 V
  let m := t*3^(b/2)
  1 < D → B/D=3 → 5 ≤ h → h ∣ D+1 → 7*V < B → 4 ≤ b → 4 ∣ b →
    t^2*V < (2*k+2)^(2^(k*2)) →
    (∀ p ∈ m.primeFactors, p%3=1 → ¬ 3 ∣ 2*m.factorization p+1) →
    (∀ p ∈ m.primeFactors, ∀ l : ℕ, l ∣ 2*m.factorization p+1 →
      (p%8=1 → l%8=1 ∨ l%8=3) ∧ (p%8=3 → l%4=1) ∧
      (p%8=5 → l%8=1 ∨ l%8=7) ∧ (3 ∣ l → p%8=1 ∨ p%8=7)) →
    V ≠ 3^b

/-- A completion by a prime responsible for the factor three in the divisor sum. -/
def H2 : Prop := ∀ t : ℕ, 1 < t → Odd t → ¬ 3 ∣ t →
  let k := t.primeFactors.card+1
  let B := 2*t^2
  let D := B-sigma 1 (t^2)
  let r := B/D
  let h := B-D*r
  let V := (D+1)/h*(r-1)+1
  let b := Nat.log r V
  let m := t*r^(b/2)
  1 < D → 0 < h → h ∣ D+1 → r.Prime → ¬ r ∣ t → (r%24=1 ∨ r%24=7) →
    r^2+r+1 ∣ B+r → V < B → 2 ≤ b → b%6=2 →
    t^2*V < (2*k+2)^(2^(k*2)) →
    (∀ p ∈ m.primeFactors, ∀ l : ℕ, l ∣ 2*m.factorization p+1 →
      (p%8=1 → l%8=1 ∨ l%8=3) ∧ (p%8=3 → l%4=1) ∧
      (p%8=5 → l%8=1 ∨ l%8=7) ∧ (3 ∣ l → p%8=1 ∨ p%8=7)) →
    V ≠ r^b

theorem main : H1 → H2 → OMA.R_oeis_a377879_R1.H3 := by
  intro h1 h2 m ho hm _ heq
  have he : sigma 1 (m^2)=2*m^2+1 := by rw [sigma_one_apply,heq]
  have hm0 : 0 < m := by omega
  have hs : ∃ r ∈ m.primeFactors, (r=3 ∨ (¬ 3 ∣ m ∧ r%3=1 ∧ 3 ∣ 2*m.factorization r+1)) := by
    by_cases hn : 3 ∣ m
    · exact ⟨3,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hn,hm0.ne'⟩,.inl rfl⟩
    obtain ⟨r,hr,hrr⟩ := prime_three hm0 he hn
    exact ⟨r,hr,.inr ⟨hn,hrr⟩⟩
  obtain ⟨r,hr,hsel⟩ := hs
  have hp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hr3 : 3 ≤ r := by
    have := Nat.odd_iff.mp (ho.of_dvd_nat hrd)
    have := hp.two_le
    omega
  obtain ⟨t,j,ht,hto,hj,htj,hjr,hco,hx⟩ := remove_block (by omega : 1 < m) ho hr
  have hb : 2 ≤ j*2 := by omega
  obtain ⟨_,hnr,hct,hcm⟩ := unpack hp hb hco ht hx
  have hnt : ¬ r ∣ t := fun hd => hnr (Nat.mem_primeFactors.mpr ⟨hp,hd,ht.ne'⟩)
  have eq := he
  have hbnd := finite_support odd_one (by positivity : 0 < m^2) ho.pow
    (show 1*sigma 1 (m^2)=(1+1)*m^2+1 by rw [one_mul];exact he)
  rw [hcm,hct,hx] at hbnd
  rw [hx,isMultiplicative_sigma.map_mul_of_coprime hco,sigma_one_apply_prime_pow hp,← mul_assoc] at eq
  have ha : 0 < sigma 1 (t^2) := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,zero_mul] at eq;omega
  obtain ⟨hD,hh,_,hquo,hdiv,hv,hlt⟩ := recover_block hr3 hb ha eq
  have hcomp := companion (Nat.sub_add_cancel (Nat.lt_of_sub_pos hh).le) hdiv
  have ht1 : 1 < t := by
    by_contra! h'
    simp [show t=1 by omega] at hD
  have hlen := length_filter hm0 ho he
  have hrlen := hlen r hr (j*2+1) (by rw [← hjr,mul_comm j])
  rcases hsel with rfl | ⟨hn,hr1,hl⟩
  · have h4 := hrlen.2.1 rfl
    have hf := geom_filter hm0 he hr (show j*2+1 ∣ 2*m.factorization 3+1 by rw [← hjr,mul_comm j])
    obtain ⟨h5,h7⟩ := tight_three hto (by omega) hcomp hf
    have test := h1 t ht1 hto hnt
    dsimp only at test
    rw [← hv,Nat.log_pow (by decide : 1 < 3),Nat.mul_div_cancel _ (by decide : 0 < 2),← htj] at test
    exact test hD hquo h5 ⟨_,hdiv⟩ h7 (by omega) (by omega) hbnd (no_three hm0 he hrd) hlen rfl
  · have ht3 : ¬ 3 ∣ t := fun hd => hn (hd.trans (htj.symm ▸ dvd_mul_right _ _))
    rw [← hjr,mul_comm 2] at hl
    have h8 := hrlen.2.2.2 hl
    have h24 : r%24=1 ∨ r%24=7 := by omega
    have test := h2 t ht1 hto ht3
    dsimp only at test
    rw [hquo,← hv,Nat.log_pow hp.one_lt,Nat.mul_div_cancel _ (by decide : 0 < 2),← htj] at test
    exact test hD hh ⟨_,hdiv⟩ hp hnt h24 (cubic_dvd hl hcomp) hlt hb (by omega) hbnd hlen rfl

end OMA.R_oeis_a377879_R1_H3_R1

