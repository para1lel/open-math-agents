import OMAReductions.R_oeis_a387423_R1

/-!
# Odd binary prefixes and deletion of the largest prime power

Credit to Antti Karttunen, OEIS A387423, @max-otc and @DevinWatson #115955.
Adapted from @para1lel #271688, #273215 and #276860.

Suppose σ(n)=Kn+r, K a power of two and 0<r<K. The largest prime p of n
exceeds 2K by Euler's product. Write n=t p^e and A=σ(t). Removing p^e
lowers the integer part of the abundancy by exactly one, recovering K.
With B=Kt and D=B−A, the simple-prime case is Dp+r=A, so p lies in an
explicit short interval. If e≥2, division gives p=B/D and the identity
(B−Dp)(1+p+...+p^(e−1))=D+r recovers e by a logarithm even before r is
known. Thus t alone determines this candidate.

Adaptive product separation bounds σ(n) by the size of the support alone.
The key is that an exact rational approximant with denominator divisible
by K would force K to divide r. Both uniform tests on t remain open.
-/

namespace OMA.R_oeis_a387423_R1_H2_R1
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


/- Odd numerator means only exact and omitted blocks occurred.
For those products the two divisibilities preserve coprimality. -/
set_option maxHeartbeats 750000 in
private lemma local73 {p e U : ℕ} (hp : p.Prime) (ho : Odd p) (he0 : 0 < e) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ y ∣ p^e * sigma 1 (p^e) ∧
      (Odd x → x ∣ p^e ∧ y ∣ sigma 1 (p^e) ∧ (x = 1 → y = 1)) ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,he⟩ := mc_block_ratio (i := e) hp
  have hne : p^e ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt he0.ne')
  have hc : Odd (p-1) → False := by rw [Nat.odd_iff] at ho ⊢; omega
  split_ifs with h h' h''
  · refine ⟨p^e,_,hsp,ha,dvd_mul_left _ _,fun _ => ⟨dvd_refl _,dvd_refl _,fun hh => (hne hh).elim⟩,
      Nat.le_mul_of_pos_left _ hp0,?_⟩
    rw [sub_self,abs_zero]; positivity
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,dvd_mul_of_dvd_left (dvd_pow_self _ he0.ne') _,
      fun h => (hc h).elim,by simp,?_⟩
    rw [abs_sub_comm,he,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast (le_of_not_ge h').trans (Nat.le_mul_of_pos_left _ hp0)
  · refine ⟨p^e,_,hsp,ha,dvd_mul_left _ _,fun _ => ⟨dvd_refl _,dvd_refl _,fun hh => (hne hh).elim⟩,
      by simp,?_⟩
    rw [sub_self,abs_zero]; positivity
  · refine ⟨1,1,Nat.one_pos,le_rfl,one_dvd _,by simp,by simp,?_⟩
    have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [he,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h))

set_option maxHeartbeats 750000 in
private lemma joint73 {m U : ℕ} (hm : 0 < m) (ho : Odd m) (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ Y ∣ m*sigma 1 m ∧
      (Odd X → X ∣ m ∧ Y ∣ sigma 1 m ∧ (X=1 → Y=1)) ∧
      Y ≤ ∏ p ∈ m.primeFactors,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ a*b ∧
        (Odd X → X ∣ a ∧ Y ∣ b ∧ (X=1 → Y=1)) ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by simp⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he0 : 0 < m.factorization p :=
        (hp'.dvd_iff_one_le_factorization hm.ne').mp (Nat.dvd_of_mem_primeFactors hp)
      obtain ⟨x,y,hy,hxy,hy',hxo,hdy,he⟩ := local73 hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) he0 hu
      obtain ⟨X,Y,hY,hXY,hY',hXo,hdY,hE⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,?_,?_,?_,?_⟩
      · rw [prod_insert hps,prod_insert hps,mul_mul_mul_comm]
        exact Nat.mul_dvd_mul hy' hY'
      · rw [prod_insert hps,prod_insert hps,Nat.odd_mul]
        rintro ⟨hx,hX⟩
        obtain ⟨hx,hy,h1⟩ := hxo hx
        obtain ⟨hX,hY,h2⟩ := hXo hX
        refine ⟨Nat.mul_dvd_mul hx hX,Nat.mul_dvd_mul hy hY,fun hh => ?_⟩
        have hx' := Nat.eq_one_of_dvd_one (hh ▸ dvd_mul_right x X : x ∣ 1)
        have hX' := Nat.eq_one_of_dvd_one (hh ▸ dvd_mul_left X x : X ∣ 1)
        rw [h1 hx',h2 hX',mul_one]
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
  obtain ⟨X,Y,hy,_,hyd,hxo,hd,he⟩ := h
  exact ⟨X,Y,hy,hyd,hxo,hd,he⟩

-- The sieve extends the support argument of #272994 and the product telescope of #271287.
set_option maxHeartbeats 750000 in
private lemma sieve74_step {n p A B U V : ℕ} (hp : p.Prime) (hn : n.Coprime p)
    (h : ∀ x : ℕ, let c := ((Icc 1 x).filter (Nat.Coprime n)).card;
                    B*c ≤ A*x+U ∧ A*x ≤ B*c+V) (x : ℕ) :
    let c := ((Icc 1 x).filter (Nat.Coprime (n*p))).card
    (p*B)*c ≤ (A*(p-1))*x+(p*(U+V)+A*(p-1)) ∧
    (A*(p-1))*x ≤ (p*B)*c+p*(U+V) := by
  let s := (Icc 1 x).filter (Nat.Coprime n)
  let t := (Icc 1 (x/p)).filter (Nat.Coprime n)
  let r := (Icc 1 x).filter (Nat.Coprime (n*p))
  have hcard : t.card + r.card = s.card := by
    have ht : t.card = (s.filter (fun a => p ∣ a)).card := by
      apply card_bij (fun a _ => a*p)
      · intro a ha
        obtain ⟨ha', hc⟩ := mem_filter.mp ha
        obtain ⟨hl, hu⟩ := mem_Icc.mp ha'
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
          ⟨Nat.mul_pos hl hp.pos, (Nat.le_div_iff_mul_le hp.pos).mp hu⟩,
          hc.mul_right hn⟩, dvd_mul_left _ _⟩
      · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hp.pos he
      · intro b hb
        obtain ⟨hb', hd⟩ := mem_filter.mp hb
        obtain ⟨hb'', hc⟩ := mem_filter.mp hb'
        obtain ⟨hl, hu⟩ := mem_Icc.mp hb''
        obtain ⟨a, rfl⟩ := hd
        refine ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩,
          (Nat.coprime_mul_iff_right.mp hc).2⟩, mul_comm _ _⟩
        · exact Nat.pos_of_mul_pos_left hl
        · rw [Nat.le_div_iff_mul_le hp.pos, mul_comm]; exact hu
    have hr : r = s.filter (fun a => ¬p ∣ a) := by
      ext a
      simp only [r, s, mem_filter, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, and_assoc]
    rw [ht, hr, card_filter_add_card_filter_not]
  have hx : B*s.card ≤ A*x+U ∧ A*x ≤ B*s.card+V := h x
  have ht : B*t.card ≤ A*(x/p)+U ∧ A*(x/p) ≤ B*t.card+V := h (x/p)
  have he : p*(t.card+r.card) = p*s.card := congrArg (p*·) hcard
  have hq : x ≤ p*(x/p)+(p-1) := by
    have := Nat.mod_add_div x p
    have := Nat.mod_lt x hp.pos
    omega
  dsimp only
  change (p*B)*r.card ≤ _ ∧ _ ≤ (p*B)*r.card+_
  have hp1 : p-1+1=p := Nat.sub_add_cancel hp.one_le
  constructor
  · nlinarith only [Nat.mul_le_mul_left p hx.1, Nat.mul_le_mul_left p ht.2,
      Nat.mul_le_mul_left A hq, congrArg (B*·) he, congrArg (fun y => A*y*x) hp1]
  · nlinarith only [Nat.mul_le_mul_left p hx.2, Nat.mul_le_mul_left p ht.1,
      Nat.mul_le_mul_left A (Nat.mul_div_le x p), congrArg (B*·) he,
      congrArg (fun y => A*y*x) hp1]

set_option maxHeartbeats 750000 in
private lemma sieve74_count (x : ℕ) :
    30030 * ((Icc 1 x).filter (Nat.Coprime 30030)).card ≤ 5760*x+378080 := by
  have h₀ (x : ℕ) : let c := ((Icc 1 x).filter (Nat.Coprime 1)).card;
                     1*c ≤ 1*x+0 ∧ 1*x ≤ 1*c+0 := by simp [Nat.card_Icc]
  have h₂ := sieve74_step (p:=2) (by decide) (by decide) h₀
  have h₃ := sieve74_step (p:=3) (by decide) (by decide) h₂
  have h₅ := sieve74_step (p:=5) (by decide) (by decide) h₃
  have h₇ := sieve74_step (p:=7) (by decide) (by decide) h₅
  have h₁₁ := sieve74_step (p:=11) (by decide) (by decide) h₇
  exact (sieve74_step (p:=13) (by decide) (by decide) h₁₁ x).1

-- Adapted from the prime-power comparison in our A65 Abundant.lean, necessary_product.
set_option maxHeartbeats 750000 in
private lemma euler74 {m : ℕ} (hm : 0 < m) :
    sigma 1 m * (∏ p ∈ m.primeFactors, (p-1)) ≤ m * (∏ p ∈ m.primeFactors, p) := by
  have hprod : (∏ p ∈ m.primeFactors, p^m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have h : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p) * (p-1)) ≤
      ∏ p ∈ m.primeFactors, p^m.factorization p * p := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow hpr, ← pow_succ]
    have hg := geom_sum_mul_add (p-1) (m.factorization p+1)
    rw [Nat.sub_add_cancel hpr.one_le] at hg
    omega
  rwa [prod_mul_distrib, prod_mul_distrib, hsprod, hprod] at h

/- Exchange every prime outside the trial list for a missing smaller candidate.
This is the reciprocal version of our comparison for A067843 (#268401). -/
set_option maxHeartbeats 750000 in
private lemma compare74 {D b : ℕ} (t s : Finset ℕ) (hD : 1 < D)
    (hl : ∀ p ∈ t, 3 ≤ p ∧ p.Prime)
    (hs : ∀ p ∈ s, 1 < p ∧ p ≤ D)
    (ho : ∀ p ∈ t, p ∉ s → D ≤ p)
    (hk : t.card ≤ s.card)
    (hc : 1000 * (∏ p ∈ s, p) < b * (∏ p ∈ s, (p-1))) :
    1000 * (∏ p ∈ t, p) < b * (∏ p ∈ t, (p-1)) := by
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
  have hdiff : (t \ s).card ≤ (s \ t).card := by
    have h₁ := card_sdiff_add_card_inter t s
    have h₂ := card_sdiff_add_card_inter s t
    rw [inter_comm] at h₂
    change t.card ≤ s.card at hk
    omega
  have hnn (p : ℕ) : 0 ≤ w p := by unfold w; positivity
  have hprod : (∏ p ∈ t, w p) ≤ ∏ p ∈ s, w p := by
    rw [← prod_inter_mul_prod_sdiff t s, ← prod_inter_mul_prod_sdiff s t, inter_comm s t]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p _ => hnn p)
    calc
      _ ≤ ∏ _p ∈ t \ s, w D := prod_le_prod (fun p _ => hnn p) fun p hp =>
        mono hD (ho p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
      _ ≤ ∏ _p ∈ s \ t, w D := by simpa only [prod_const] using pow_le_pow_right₀ hcD hdiff
      _ ≤ _ := prod_le_prod (fun _ _ => hnn _) fun p hp =>
        (hs p (mem_sdiff.mp hp).1).elim fun h k => mono h k
  unfold w at hprod
  rw [prod_div_distrib, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.cast_prod, ← Nat.cast_prod] at hprod
  have ht0 : 0 < ∏ p ∈ t, (p-1) := prod_pos fun _ hp =>
    Nat.sub_pos_of_lt (hl _ hp).2.one_lt
  have hs0 : 0 < ∏ p ∈ s, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hs p hp).1
  have hh := (div_le_div_iff₀ (by exact_mod_cast ht0) (by exact_mod_cast hs0)).mp hprod
  have hnat : (∏ p ∈ t, p)*(∏ p ∈ s, (p-1)) ≤ (∏ p ∈ s, p)*(∏ p ∈ t, (p-1)) := by
    exact_mod_cast hh
  have hlt : 1000*(∏ p ∈ t, p) < b*(∏ p ∈ t, (p-1)) := by
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ s, (p-1))
    nlinarith only [hnat, Nat.mul_lt_mul_of_pos_right hc ht0]
  exact hlt
/- An integral version of Bernoulli's inequality, arranged to telescope. -/
set_option maxHeartbeats 750000 in
private lemma local74_step (n x p : ℕ) (hp : x+n ≤ p) :
    x*p^n ≤ (x+n)*(p-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (x+n)*p ≤ (x+(n+1))*(p-1) := by
      rw [Nat.mul_sub,mul_one];exact Nat.le_sub_of_add_le (by nlinarith)
    rw [pow_succ,pow_succ,← mul_assoc]
    apply le_trans (Nat.mul_le_mul_right p (ih (by omega)))
    rw [mul_right_comm,mul_comm ((p-1)^n),← mul_assoc (x+(n+1))]
    exact Nat.mul_le_mul_right _ hs

set_option maxHeartbeats 750000 in
private lemma trial74 {t : Finset ℕ} (hl : ∀ p ∈ t, 3 ≤ p ∧ p.Prime) (D b k : ℕ)
    (hk : t.card ≤ k) (hD : 1 < D)
    (hc : let s := (range D).filter fun q => 3 ≤ q ∧ Nat.Prime q
          k ≤ s.card ∧ 1000*(∏ p ∈ s, p) < b*(∏ p ∈ s, (p-1))) :
    1000 * (∏ p ∈ t, p) < b * (∏ p ∈ t, (p-1)) := by
  let s := (range D).filter fun q => 3 ≤ q ∧ Nat.Prime q
  refine compare74 t s hD hl ?_ ?_ (hk.trans hc.1) hc.2
  · intro p hp
    obtain ⟨h,_,hp⟩ := mem_filter.mp hp
    exact ⟨hp.one_lt,(mem_range.mp h).le⟩
  · intro p hp hnot
    exact le_of_not_gt (fun h => hnot (mem_filter.mpr ⟨mem_range.mpr h, hl p hp⟩))

set_option maxHeartbeats 750000 in
private lemma trial74_big {t : Finset ℕ} (hl : ∀ p ∈ t, 3 ≤ p ∧ p.Prime)
    (hk : t.card ≤ 140) : 1000 * (∏ p ∈ t, p) < 5994 * (∏ p ∈ t, (p-1)) := by
  exact trial74 hl 812 5994 140 hk (by decide) (by decide +kernel)

set_option maxHeartbeats 750000 in
private lemma sieve74_max {s : Finset ℕ} (hl : ∀ p ∈ s, 3 ≤ p ∧ p.Prime)
    (hk : 140 < s.card) {x : ℕ} (hu : ∀ p ∈ s, p ≤ x) : 5*(s.card-13) ≤ x := by
  have hsub : s ⊆ ((Icc 3 13).filter Nat.Prime) ∪ ((Icc 1 x).filter (Nat.Coprime 30030)) := by
    intro p hp
    obtain ⟨h, hpr⟩ := hl p hp
    by_cases hs : p ≤ 13
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h,hs⟩, hpr⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, hu p hp⟩, Nat.Coprime.symm ?_⟩
    rw [show 30030 = 2*3*5*7*11*13 by decide]
    simp only [Nat.coprime_mul_iff_right]
    simp only [hpr.coprime_iff_not_dvd]
    exact ⟨⟨⟨⟨⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩,
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩,
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩,
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩,
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩
  have hb := (card_le_card hsub).trans (card_union_le _ _)
  rw [show ((Icc 3 13).filter Nat.Prime).card = 5 by decide +kernel] at hb
  have := sieve74_count x
  omega

set_option maxHeartbeats 750000 in
private lemma telescope74 (s : Finset ℕ) (hl : ∀ p ∈ s, 3 ≤ p ∧ p.Prime)
    (hk : 140 ≤ s.card) :
    (∏ p ∈ s, p)^5 ≤ 61*(s.card-13)*(∏ p ∈ s, (p-1))^5 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hb : s.card ≤ 140
    · have h := Nat.pow_le_pow_left (trial74_big hl hb).le 5
      rw [mul_pow, mul_pow] at h
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000^5 by decide)
      rw [← mul_assoc, show s.card-13 = 127 by omega]
      exact h.trans (Nat.mul_le_mul_right _ (by decide))
    have hn := card_pos.mp (show 0 < s.card by omega)
    let p := s.max' hn
    have hp : p ∈ s := max'_mem _ hn
    have hc : s.card-13 = ((s.erase p).card-13)+1 := by rw [card_erase_of_mem hp]; omega
    have hi := ih (s.erase p) (erase_ssubset hp) (fun q hq => hl q (mem_of_mem_erase hq))
      (by rw [card_erase_of_mem hp]; omega)
    have hmax : 5*((s.erase p).card-13)+5 ≤ p := by
      have h := sieve74_max hl (by omega) (x:=p) (fun q hq => le_max' _ _ hq)
      omega
    have hs : ((s.erase p).card-13)*p^5 ≤ (s.card-13)*(p-1)^5 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 5 by decide)
      rw [← mul_assoc, ← mul_assoc, hc, mul_add, mul_one]
      exact local74_step 5 _ _ hmax
    rw [← mul_prod_erase _ _ hp, ← mul_prod_erase _ (fun p => p-1) hp, mul_pow, mul_pow]
    apply le_trans (Nat.mul_le_mul_left _ hi)
    nlinarith only [Nat.mul_le_mul_right (61*(∏ q ∈ s.erase p, (q-1))^5) hs]

set_option maxHeartbeats 750000 in
private lemma sieve74 {L m : ℕ} (hm : Odd m) (he : L*m < sigma 1 m) (hL : 4 ≤ L) :
    21 ≤ m.primeFactors.card ∧ (5 ≤ L → 54 ≤ m.primeFactors.card) ∧
    (6 ≤ L → 141 ≤ m.primeFactors.card ∧ L^5 < 61*(m.primeFactors.card-13)) ∧
    21*L^4 ≤ 256*m.primeFactors.card ∧ L^5 < 61*m.primeFactors.card := by
  have hl (p : ℕ) (hp : p ∈ m.primeFactors) : 3 ≤ p ∧ p.Prime := by
    have ho := Nat.odd_iff.mp (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    exact ⟨by omega, Nat.prime_of_mem_primeFactors hp⟩
  let P := ∏ p ∈ m.primeFactors, p
  let Q := ∏ p ∈ m.primeFactors, (p-1)
  have hq : 0 < Q := prod_pos fun _ hp => Nat.sub_pos_of_lt (hl _ hp).2.one_lt
  have hr : L*Q < P := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    rw [← mul_assoc, mul_comm m L]
    exact (Nat.mul_lt_mul_of_pos_right he hq).trans_le (euler74 hm.pos)
  have hh {b : ℕ} (hc : 1000*P < b*Q) : 1000*L < b := by
    apply Nat.lt_of_mul_lt_mul_right (a := Q)
    rw [mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_left hr (by decide : 0 < 1000)).trans hc
  have h4 : 21 ≤ m.primeFactors.card := by
    by_contra! h
    have := hh (trial74 hl 74 4000 20 (by omega) (by decide) (by decide +kernel))
    omega
  have h5 (hL5 : 5 ≤ L) : 54 ≤ m.primeFactors.card := by
    by_contra! h
    have := hh (trial74 hl 252 5000 53 (by omega) (by decide) (by decide +kernel))
    omega
  have h6 (hL6 : 6 ≤ L) : 141 ≤ m.primeFactors.card ∧ L^5 < 61*(m.primeFactors.card-13) := by
    have hk : 141 ≤ m.primeFactors.card := by
      by_contra! h
      have := hh (trial74_big hl (by omega))
      omega
    refine ⟨hk, ?_⟩
    have hr' := Nat.pow_lt_pow_left hr (by decide : 5 ≠ 0)
    rw [mul_pow] at hr'
    exact Nat.lt_of_mul_lt_mul_right (hr'.trans_le (telescope74 _ hl (by omega)))
  refine ⟨h4, h5, h6, ?_⟩
  by_cases h : 6 ≤ L
  · obtain ⟨hk,hp⟩ := h6 h
    have h45 : 6*L^4 ≤ L^5 := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ h
    omega
  · interval_cases L
    · norm_num; omega
    · have := h5 (by decide)
      norm_num
      omega

set_option maxHeartbeats 750000 in
private lemma support89 {m l : ℕ} (ho : Odd m) (he : 2^l*m < sigma 1 m)
    (hl : 2 ≤ 2^l) :
    4^l < 2*m.primeFactors.card+1 ∧
    (4 ≤ 2^l → 21 ≤ m.primeFactors.card) ∧
    (8 ≤ 2^l → 141 ≤ m.primeFactors.card ∧ (2^l)^5 < 61*(m.primeFactors.card-13)) := by
  have hl' (p) (hp : p ∈ m.primeFactors) : 3 ≤ p ∧ p.Prime := by
    have h := Nat.prime_of_mem_primeFactors hp
    have ht := h.two_le
    have hn := (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)).not_two_dvd_nat
    exact ⟨by omega,h⟩
  by_cases h4 : 4 ≤ 2^l
  · obtain ⟨h,_,h6,hpow,_⟩ := sieve74 ho he h4
    refine ⟨?_,fun _ => h,fun h => h6 (by omega)⟩
    have hx : 4^l=(2^l)^2 := by rw [← pow_mul,mul_comm,pow_mul];rfl
    have hsq : 16 ≤ (2^l)^2 := Nat.pow_le_pow_left h4 2
    rw [hx]
    nlinarith only [hpow,hsq, Nat.mul_le_mul_right ((2^l)^2) hsq]
  have hl1 : l=1 := by
    by_contra! h
    have : 2 ≤ l := by by_contra! hn;interval_cases l <;> simp_all
    exact h4 (Nat.pow_le_pow_right (by decide : 0 < 2) this)
  subst l
  have h3 : 3 ≤ m.primeFactors.card := by
    by_contra! h
    have hx := trial74 hl' 6 2000 2 (by omega) (by decide) (by decide +kernel)
    have hq : 0 < ∏ p ∈ m.primeFactors, (p-1) := prod_pos fun _ hp => Nat.sub_pos_of_lt (hl' _ hp).2.one_lt
    have hr : 2^1*(∏ p ∈ m.primeFactors, (p-1)) < ∏ p ∈ m.primeFactors,p := by
      apply Nat.lt_of_mul_lt_mul_left (a := m)
      rw [← mul_assoc,mul_comm m (2^1)]
      exact (Nat.mul_lt_mul_of_pos_right he hq).trans_le (euler74 ho.pos)
    omega
  norm_num
  omega

set_option maxHeartbeats 750000 in
private lemma sep74 {L u v X Y m S U s : ℕ} (hL : 0 < L) (hne : L*v*X ≠ u*Y)
    (hy : 0 < Y) (hu : 0 < U) (hv : v ≤ 2*u)
    (herr : |(X:ℚ)/Y-(m:ℚ)/S| ≤ (s:ℚ)/U)
    (hrem : |L*(v:ℚ)*(m/S)-(u:ℚ)| ≤ 3*L*u/U)
    (hden : (2*L*s+3*L)*u*Y < U) : False := by
  have hsmall : |L*(v:ℚ)*X-u*Y| < 1 := by
    rw [show L*(v:ℚ)*X-u*Y = (L*v*((X:ℚ)/Y-(m:ℚ)/S)+(L*v*((m:ℚ)/S)-u))*Y by
      field_simp; ring, abs_mul,abs_of_pos (by exact_mod_cast hy : (0:ℚ)<Y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity))
    rw [abs_mul,abs_of_nonneg (show (0:ℚ) ≤ L*v by positivity)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left herr (by positivity)) hrem) (by positivity))
    rw [← mul_div_assoc,← add_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show (L*v*s+3*L*u)*Y < U by
      apply lt_of_le_of_lt _ hden
      apply Nat.mul_le_mul_right
      nlinarith only [Nat.mul_le_mul_right s (Nat.mul_le_mul_left L hv)])
  obtain ⟨hl,hr⟩ := abs_lt.mp hsmall
  have h₁ : L*v*X < u*Y+1 := by exact_mod_cast (show L*(v:ℚ)*X < u*Y+1 by linarith)
  have h₂ : u*Y < L*v*X+1 := by exact_mod_cast (show (u:ℚ)*Y < L*v*X+1 by linarith)
  have heq : L*v*X=u*Y := by omega
  exact hne heq


set_option maxHeartbeats 750000 in
private lemma bound90 {m l r : ℕ} (hm : Odd m) (hr : 0<r) (ht : r<2^l)
    (he : sigma 1 m=2^l*m+r) :
    let j := m.primeFactors.card
    sigma 1 m < ((2*j+3)*(2*j+1)+1)^(2^(j*2)) := by
  let K := 2^l
  have hl : 2 ≤ 2^l := by omega
  obtain ⟨hsize,_,_⟩ := support89 hm (by omega : 2^l*m<sigma 1 m) hl
  have hj : 2^l ≤ 2*m.primeFactors.card+1 := (Nat.pow_le_pow_left (by decide : 2 ≤ 4) l).trans hsize.le
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (2*K*m.primeFactors.card+3*K+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  have hu : 0<U := lt_of_lt_of_le (by positivity) hU
  obtain ⟨x,y,hy,hd,_,hwy,hg⟩ := joint73 hm.pos hm hu
  have hdy : (2*K*m.primeFactors.card+3*K)*1*y<U := by
    rw [mul_one,prod_product] at hprod
    simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
    apply lt_of_lt_of_le _ hprod
    rw [mul_one]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hy)
    exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))
  apply lt_of_lt_of_le _ (hmax.trans (Nat.pow_le_pow_left (by unfold K; nlinarith only [hj,Nat.mul_le_mul_right m.primeFactors.card hj]) _))
  by_contra! h
  have hne : K*1*x ≠ 1*y := by
    intro hx
    rw [mul_one,one_mul] at hx
    have hds := (hm.coprime_two_left.pow_left l).dvd_of_dvd_mul_left
      (dvd_trans (show 2^l ∣ y by rw [← hx];exact dvd_mul_right _ _) hd)
    rw [he] at hds
    exact ht.not_ge (Nat.le_of_dvd hr ((Nat.dvd_add_right (dvd_mul_right _ _)).mp hds))
  have hS := sigma_pos 1 m hm.pos.ne'
  have hE : (sigma 1 m : ℚ)=(K:ℚ)*m+r := by exact_mod_cast he
  refine sep74 (by unfold K;positivity) hne hy hu (by decide) hg ?_ hdy
  rw [show (K:ℚ)*((1:ℕ):ℚ)*(m/sigma 1 m)-((1:ℕ):ℚ) = -((r:ℚ)/sigma 1 m) by
    push_cast;field_simp;linarith only [hE],abs_neg,abs_of_pos (by positivity : (0:ℚ)<r/sigma 1 m)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show r*U ≤ 3*K*1*sigma 1 m from Nat.mul_le_mul (by unfold K;omega) h)

-- The Euler product estimate and cancellation follow @para1lel's euler74 and sieve74.
set_option maxHeartbeats 750000 in
private lemma largest90 {n K : ℕ} (hn : 2 ≤ n) (ho : Odd n) (he : K*n < sigma 1 n) :
    ∃ p e t : ℕ, p.Prime ∧ 2*K < p ∧ 0 < e ∧ 0 < t ∧ p.Coprime t ∧ n=t*p^e := by
  have hne := Nat.nonempty_primeFactors.mpr hn
  let p := n.primeFactors.max' hne
  have hp : p ∈ n.primeFactors := max'_mem _ hne
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hn0 := ho.pos.ne'
  refine ⟨p, n.factorization p, _, hpr, ?_,
    hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp),
    Nat.ordCompl_pos p hn0, Nat.coprime_ordCompl hpr hn0, ?_⟩
  · have hsub : n.primeFactors ⊆ Icc 3 p := by
      intro q hq
      have := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
      have := (Nat.prime_of_mem_primeFactors hq).two_le
      exact mem_Icc.mpr ⟨by omega, le_max' _ _ hq⟩
    have hpos (s : Finset ℕ) (hs : s ⊆ Icc 3 p) : 0 < ∏ q ∈ s, (q-1) := by
      apply prod_pos
      intro q hq
      have := (mem_Icc.mp (hs hq)).1
      omega
    have hr : K*(∏ q ∈ n.primeFactors, (q-1)) < ∏ q ∈ n.primeFactors, q := by
      apply Nat.lt_of_mul_lt_mul_left (a := n)
      rw [← mul_assoc, mul_comm n K]
      exact (Nat.mul_lt_mul_of_pos_right he (hpos _ hsub)).trans_le (euler74 ho.pos)
    have hfull : K*(∏ q ∈ Icc 3 p, (q-1)) < ∏ q ∈ Icc 3 p, q := by
      rw [← prod_sdiff hsub, ← prod_sdiff hsub, mul_left_comm]
      refine (Nat.mul_lt_mul_of_pos_left hr (hpos _ sdiff_subset)).trans_le ?_
      exact Nat.mul_le_mul_right _ (prod_le_prod (fun _ _ => Nat.zero_le _) fun q _ => Nat.sub_le q 1)
    have htel (b : ℕ) (hb : 2 ≤ b) :
        2*(∏ q ∈ Icc 3 b, q) = b*(∏ q ∈ Icc 3 b, (q-1)) := by
      induction b, hb using Nat.le_induction with
      | base => rfl
      | succ b hb ih =>
        have hl : 3 ≤ b+1 := by omega
        rw [prod_Icc_succ_top hl, prod_Icc_succ_top hl, Nat.add_sub_cancel, ← mul_assoc, ih]
        ac_rfl
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ q ∈ Icc 3 p, (q-1))
    rw [mul_assoc, ← htel p hpr.two_le]
    exact Nat.mul_lt_mul_of_pos_left hfull (by decide)
  · rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm

/- Adapted from @para1lel's recovery argument in #271688. The unknown remainder
changes the estimated geometric sum by less than its next term. -/
set_option maxHeartbeats 750000 in
private lemma power90 {A B p e K r : ℕ} (hp : 2*K < p) (hk : 2 ≤ K) (hr : 0 < r)
    (ht : r < K) (hab : A < B) (hb : 2 ≤ e)
    (he : A*(∑ i ∈ range (e+1), p^i) = B*p^e+r) :
    let D := B-A
    let h := B-D*p
    0 < h ∧ h < D ∧ B/D = p ∧ Nat.log p (((D+K-1)/h)*(p-1)+1) = e := by
  let T := ∑ i ∈ range e, p^i
  have hT : 1+p ≤ T := by
    have hw := sum_le_sum_of_subset (f := fun i => p^i) (range_mono hb)
    simpa [sum_range_succ, T] using hw
  have hg : T*(p-1)+1 = p^e := by
    simpa only [show p-1+1=p by omega] using geom_sum_mul_add (p-1) e
  have hg' : T*p+1 = p^e+T := by
    rw [Nat.mul_sub, mul_one] at hg
    have := Nat.mul_le_mul_left T (show 1 ≤ p by omega)
    omega
  rw [sum_range_succ] at he
  change A*(T+p^e) = _ at he
  let D := B-A
  have eD : D+A=B := by unfold D; omega
  have eT : D*p*T+(D+r)=B*T := by
    nlinarith only [he, congrArg (D*·) hg', congrArg (·*p^e) eD, congrArg (·*T) eD]
  have hlt : D*p < B := by
    by_contra! h
    have := Nat.mul_le_mul_right T h
    omega
  let H := B-D*p
  have hH : H+D*p = B := by unfold H; omega
  have hx : D+r=H*T := by
    have h := congrArg (·*T) hH
    rw [add_mul] at h
    omega
  have hpos : 0 < H := by omega
  have hsmall : H < D := by
    have hu := Nat.mul_le_mul_left H hT
    rw [mul_add, mul_one] at hu
    have := Nat.le_mul_of_pos_left p hpos
    omega
  refine ⟨hpos, hsmall, ?_, ?_⟩
  · exact Nat.div_eq_of_lt_le (k := p) (n := D) (by rw [mul_comm]; exact hlt.le)
      (by rw [add_mul, one_mul, mul_comm p]; omega)
  · let q := (D+K-1)/H
    have hlo : T ≤ q := by
      apply (Nat.le_div_iff_mul_le hpos).2
      rw [mul_comm, ← hx]
      omega
    have hhi : q < T+p^e := by
      apply (Nat.div_lt_iff_lt_mul hpos).2
      rw [add_mul, mul_comm T, ← hx]
      have := Nat.le_self_pow (show e ≠ 0 by omega) p
      have := Nat.le_mul_of_pos_right (p^e) hpos
      omega
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact hg.symm.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlo) 1)
    · have hg₂ : (T+p^e)*(p-1)+1 = p^(e+1) := by
        simpa only [show p-1+1=p by omega, sum_range_succ, T] using geom_sum_mul_add (p-1) (e+1)
      exact lt_of_lt_of_eq (Nat.add_lt_add_right
        (Nat.mul_lt_mul_of_pos_right hhi (show 0 < p-1 by omega)) 1) hg₂

-- The largest prime lies above 2K. Its removal drops the integer part
-- of the abundancy by exactly one, for every exponent including one.
set_option maxHeartbeats 750000 in
private lemma quotient90 {t p e r A K : ℕ} (ht : 0<t) (hp : 2*K < p) (hK : 2 ≤ K)
    (he : 0<e) (hr : 0<r) (hl : r<K)
    (hs : A*(∑ i ∈ range (e+1),p^i) = K*t*p^e+r) :
    A<K*t ∧ (K*t-A)*p<K*t ∧ A/t+1=K := by
  let T := ∑ i ∈ range e,p^i
  have hT : 1 ≤ T := by
    have hu := sum_le_sum_of_subset (f:=fun i => p^i) (range_mono he)
    simpa [sum_range_succ,T] using hu
  rw [sum_range_succ,mul_add] at hs
  change A*T+A*p^e=K*t*p^e+r at hs
  have hab : A<K*t := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right (p^e) h
    have h₂ := Nat.le_mul_of_pos_right A hT
    have h₃ := Nat.le_mul_of_pos_right K ht
    omega
  let D := K*t-A
  have hD : D+A=K*t := Nat.sub_add_cancel hab.le
  have hg : T*(p-1)+1 = p^e := by
    simpa only [show p-1+1=p by omega] using geom_sum_mul_add (p-1) e
  have hg' : T*p+1 = p^e+T := by
    rw [Nat.mul_sub,mul_one] at hg
    have := Nat.mul_le_mul_left T (show 1 ≤ p by omega)
    omega
  have hid : D*p*T+(D+r)=K*t*T := by
    nlinarith only [hs,congrArg (D*·) hg',congrArg (·*p^e) hD,congrArg (·*T) hD]
  have hdp : D*p<K*t := by
    by_contra! h
    have := Nat.mul_le_mul_right T h
    omega
  have hsmall : D < t := by
    by_contra! h
    have := Nat.mul_le_mul (show K ≤ p by omega) h
    rw [mul_comm p] at this
    omega
  refine ⟨hab,hdp,?_⟩
  have hu := (Nat.div_lt_iff_lt_mul ht).mpr hab
  have hlo : K-1 ≤ A/t := by
    rw [Nat.le_div_iff_mul_le ht,Nat.sub_mul,one_mul]
    omega
  omega

set_option maxHeartbeats 750000 in
private lemma simple90 {p A B K r : ℕ} (hr : 0<r) (ht : r<K) (hab : A<B)
    (hs : A*(1+p) = B*p+r) :
    (B-A)*p+r=A ∧ (p ∈ Icc ((A+(B-A)-K)/(B-A)) ((A-1)/(B-A))) := by
  have hd : 0 < B-A := Nat.sub_pos_of_lt hab
  have h : (B-A)*p+r=A := by
    rw [Nat.sub_mul]
    rw [mul_add,mul_one] at hs
    have := Nat.mul_le_mul_right p hab.le
    omega
  refine ⟨h,mem_Icc.mpr ⟨?_,?_⟩⟩
  · rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hd,Nat.succ_mul,mul_comm p]
    omega
  · rw [Nat.le_div_iff_mul_le hd,mul_comm p]
    omega

def H1 : Prop :=
  ∀ t : ℕ, 0<t → Odd t →
    let A := sigma 1 t
    let K := A/t+1
    let D := K*t-A
    (∃ k : ℕ, 1≤k ∧ K=2^k) →
    ∀ p ∈ Icc ((A+D-K)/D) ((A-1)/D), p.Prime → 2*K<p → p.Coprime t →
      let j := (t*p).primeFactors.card
      A*(1+p) < ((2*j+3)*(2*j+1)+1)^(2^(j*2)) →
      K ≤ A-D*p

def H2 : Prop :=
  ∀ t : ℕ, 0<t → Odd t →
    let A := sigma 1 t
    let K := A/t+1
    let B := K*t
    let D := B-A
    let p := B/D
    let h := B-D*p
    let e := Nat.log p (((D+K-1)/h)*(p-1)+1)
    let j := (t*p^e).primeFactors.card
    (∃ k : ℕ, 1≤k ∧ K=2^k) → p.Prime → 2*K<p → p.Coprime t →
    0<h → h<D → 2≤e →
    let V := A*(∑ i ∈ range (e+1),p^i)
    V < ((2*j+3)*(2*j+1)+1)^(2^(j*2)) → B*p^e < V → B*p^e+K ≤ V

set_option maxHeartbeats 1250000 in
theorem main : H1 → H2 → OMA.R_oeis_a387423_R1.H2 := by
  intro h1 h2 n hn ho k r hk hr he
  by_cases hz : r=0
  · exact ⟨k,by simpa [hz] using he⟩
  have hr0 : 0<r := by omega
  have hK : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have hmax := bound90 ho hr0 hr he
  obtain ⟨p,e,t,hp,hpk,he0,ht,hpt,hnt⟩ := largest90 hn ho (by omega : 2^k*n<sigma 1 n)
  have hto := ho.of_dvd_nat (show t ∣ n by rw [hnt];exact dvd_mul_right _ _)
  have hprod : sigma 1 n = sigma 1 t * (∑ i ∈ range (e+1),p^i) := by
    rw [hnt,isMultiplicative_sigma.map_mul_of_coprime (hpt.symm.pow_right e),sigma_one_apply_prime_pow hp]
  rw [hprod,hnt,← mul_assoc] at he
  dsimp only at hmax
  rw [hprod,hnt] at hmax
  obtain ⟨hab,_,hkq⟩ := quotient90 ht hpk hK he0 hr0 hr he
  exfalso
  by_cases he1 : e=1
  · subst e
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add] at he hmax
    obtain ⟨hs,hpI⟩ := simple90 hr0 hr hab he
    specialize h1 t ht hto
    dsimp only at h1
    rw [hkq] at h1
    have := h1 ⟨k,hk,rfl⟩ p hpI hp hpk hpt hmax
    omega
  · have he2 : 2≤e := by omega
    obtain ⟨hh,hD,hd,hlog⟩ := power90 hpk hK hr0 hr hab he2 he
    specialize h2 t ht hto
    dsimp only at h2
    rw [hkq,hd,hlog] at h2
    have := h2 ⟨k,hk,rfl⟩ hp hpk hpt hh hD he2 hmax (by rw [he];omega)
    omega

end OMA.R_oeis_a387423_R1_H2_R1

