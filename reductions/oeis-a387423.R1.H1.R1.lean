import OMAReductions.R_oeis_a387423_R1

/-!
# An even integer whose binary expansion is a prefix of its divisor sum

Credit to Antti Karttunen (OEIS A387423), @max-otc and @DevinWatson
(#115955). The separation and support estimates extend @para1lel #273215
on A336701, following @Air-crypto #175414 and @sbkoth note #2038669.
The norm argument generalizes Cattaneo's even quasiperfect obstruction.

Write n=2^a m, M=2^(a+1)−1 and L=2^(k−1). Then Mσ(m)=L(M+1)m+r.
For 0<r<2L the value of m determines L by a binary logarithm. Also
M(σ(m)−Lm)=Lm+r. The interval for M contains at most one Mersenne
number, recovered by another logarithm. A gap estimate bounds σ(n)
in terms of the number of distinct odd primes alone. When M is omitted
from the approximation, an exact denominator proportional to L would
force L to divide r, hence r=L even in the enlarged remainder range.

The odd remainder test uses square odd parts. The even remainder test
bounds the number of odd exponents. Both uniform exclusions remain open.
-/

namespace OMA.R_oeis_a387423_R1_H1_R1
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

/- The omitted Mersenne factor could a priori leave an exact reciprocal
of a power of two. Then L divides the error N, forcing N = L. All blocks
contributing to an odd numerator are exact, so this numerator divides N. -/
set_option maxHeartbeats 750000 in
private lemma exclude74 {X Y m M S l N : ℕ} (ho : Odd m) (hm : Odd M)
    (hl : 2 ≤ 2^l) (hn : 0 < N) (hn' : N < 2*2^l)
    (he : M*S=2^l*(M+1)*m+N) (hy : Y ∣ m*S)
    (hex : Odd X → X ∣ m ∧ Y ∣ S ∧ (X=1 → Y=1)) :
    ¬ 2*2^l ∣ Y ∧ 2^l*X ≠ Y := by
  have hb : 2*2^l ∣ 2^l*(M+1)*m := dvd_mul_of_dvd_left
    (by rw [mul_comm 2];exact Nat.mul_dvd_mul_left _ hm.add_one.two_dvd) _
  have hN (z : ℕ) (hz : z ∣ 2*2^l) (hyz : z ∣ Y) : z ∣ N := by
    have hc : z.Coprime m := (ho.coprime_two_left.pow_left (l+1)).of_dvd_left
      (by rw [pow_succ'];exact hz)
    have hd := dvd_mul_of_dvd_right (hc.dvd_of_dvd_mul_left (hyz.trans hy)) M
    rw [he] at hd
    exact (Nat.dvd_add_right (hz.trans hb)).mp hd
  have h2 : ¬ 2*2^l ∣ Y := fun h => hn'.not_ge (Nat.le_of_dvd (by omega) (hN _ dvd_rfl h))
  refine ⟨h2,fun hh => ?_⟩
  have hL := hN (2^l) (dvd_mul_left _ _) (hh ▸ dvd_mul_right _ _)
  have heL : N=2^l := by
    have hlow := Nat.le_of_dvd hn hL
    by_contra! hne
    have := Nat.le_of_dvd (show 0 < N - 2^l by omega) (Nat.dvd_sub hL dvd_rfl)
    omega
  have hxo : Odd X := by
    rw [← Nat.not_even_iff_odd]
    intro hx
    apply h2
    rw [← hh,mul_comm 2]
    exact Nat.mul_dvd_mul_left _ hx.two_dvd
  obtain ⟨hx,hs,h1⟩ := hex hxo
  have hxs := (dvd_mul_left X _).trans (hh ▸ hs : 2^l*X ∣ S)
  have hd := dvd_mul_of_dvd_right hxs M
  rw [he] at hd
  have hxN := (Nat.dvd_add_right (dvd_mul_of_dvd_right hx (2^l*(M+1)))).mp hd
  have hxl : X = 1 := Nat.eq_one_of_dvd_one (by
    rw [heL] at hxN
    simpa [(hxo.coprime_two_left.pow_left l).gcd_eq_one] using Nat.dvd_gcd hxN (dvd_refl X))
  rw [h1 hxl,hxl,mul_one] at hh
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
private lemma gap74 {L M X Y m S U s N : ℕ} (ho : Odd M) (hLM : L.Coprime M) (hl : 2 ≤ L)
    (h4 : ¬ 2*L ∣ Y) (h2 : L*X ≠ Y) (hn : 0 < N) (hn' : N < 2*L)
    (hy : 0 < Y) (hu : 0 < U) (hs : U ≤ M*S) (hm : 0 < m) (hlm : m ≤ S)
    (he : M*S = L*(M+1)*m+N) (herr : |(X:ℚ)/Y-(m:ℚ)/S| ≤ (s:ℚ)/U)
    (hden : (2*L*s+3*L)*(if M ≤ U then M else 1)*Y < U) : False := by
  have hS := hm.trans_le hlm
  have hM := ho.pos
  have hL : 0 < L := by omega
  have hN := hn
  have he' : (M:ℚ)*S = L*(M+1:ℚ)*m+N := by exact_mod_cast he
  split at hden
  next h =>
    refine sep74 (v := M+1) hL ?_ hy hu (by omega) herr ?_ hden
    · intro hh
      apply h4
      have hc : (2*L).Coprime M := ho.coprime_two_left.mul_left hLM
      apply hc.dvd_of_dvd_mul_left
      rw [← hh]
      exact dvd_mul_of_dvd_left (by rw [mul_comm 2];exact Nat.mul_dvd_mul_left _ ho.add_one.two_dvd) _
    rw [show (L:ℚ)*((M+1:ℕ):ℚ)*(m/S)-M = -(N/S) by
      push_cast;field_simp;linear_combination -he',abs_neg,abs_of_pos (by positivity : (0:ℚ)<N/S)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show N*U ≤ 3*L*M*S by rw [mul_assoc (3*L)];exact Nat.mul_le_mul (by omega) hs)
  next h =>
    refine sep74 (v := 1) hL (by simpa using h2) hy hu (by decide) herr ?_ hden
    rw [show (L:ℚ)*((1:ℕ):ℚ)*(m/S)-((1:ℕ):ℚ) = -((L*m+N)/(M*S)) by
      push_cast;field_simp;linear_combination -he',abs_neg,abs_of_pos (by positivity : (0:ℚ)<(L*m+N)/(M*S))]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (L*m+N)*U ≤ 3*L*1*(M*S) by
      rw [mul_comm M,← mul_assoc]
      exact Nat.mul_le_mul (by nlinarith [Nat.mul_le_mul_left L hlm,Nat.le_mul_of_pos_right L hS]) (le_of_not_ge h))

/- A single additional weight M handles the entire power of two.
Consequently the bound only depends on the number of distinct odd primes. -/
set_option maxHeartbeats 750000 in
private lemma uniform74 {l N M m : ℕ} (hM : Odd M) (hm : 0 < m) (ho : Odd m)
    (hl : 2 ≤ 2^l) (hn : 0 < N) (hn' : N < 2*2^l)
    (he : M*sigma 1 m=2^l*(M+1)*m+N) :
    M*sigma 1 m < (2*2^l*m.primeFactors.card+3*2^l+1)^(2^(m.primeFactors.card*2+1)) := by
  let A := 2*2^l*m.primeFactors.card+3*2^l+1
  let s := m.primeFactors ×ˢ (univ : Finset Bool)
  let w (i : ℕ × Bool) := if i.1 = 0 then M else
    if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hnot : (0,false) ∉ s := fun h => (Nat.prime_of_mem_primeFactors
    (mem_product.mp h).1).ne_zero rfl
  have hw (i : ℕ × Bool) (hi : i ∈ insert (0,false) s) : 0 < w i := by
    rcases mem_insert.mp hi with rfl|hi
    · exact hM.pos
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w;rw [if_neg hp.ne_zero]
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold w A _ hw 1 Nat.one_pos
  rw [mul_one,card_insert_of_notMem hnot,show s.card = m.primeFactors.card*2 by
    unfold s;rw [card_product,show (univ : Finset Bool).card = 2 by decide]] at hmax
  have hu : 0 < U := lt_of_lt_of_le (by unfold A;positivity) hU
  obtain ⟨X,Y,hy,hyz,ht,hd,herr⟩ := joint73 hm ho hu
  obtain ⟨h4,h2⟩ := exclude74 ho hM hl hn hn' he hyz ht
  have hden : (2*2^l*m.primeFactors.card+3*2^l)*(if M ≤ U then M else 1)*Y < U := by
    rw [mul_one,prod_insert hnot,show w (0,false) = M from rfl,← mul_assoc] at hprod
    apply lt_of_lt_of_le _ hprod
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
      (show 2*2^l*m.primeFactors.card+3*2^l < A by unfold A;omega)
      (by split;exact hM.pos;exact Nat.one_pos)) hy)
    apply Nat.mul_le_mul_left
    apply hd.trans
    unfold s
    rw [prod_product]
    apply le_of_eq
    refine prod_congr rfl (fun p hp => ?_)
    simp only [Fintype.prod_bool,w,(Nat.prime_of_mem_primeFactors hp).ne_zero,
      if_true,if_false,Bool.false_eq_true]
    exact mul_comm _ _
  apply lt_of_lt_of_le _ hmax
  by_contra! h
  have hms : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩)
  exact gap74 hM (hM.coprime_two_left.pow_left l) hl h4 h2 hn hn' hy hu h hm hms he herr hden

set_option maxHeartbeats 750000 in
private lemma only74 {m M l N : ℕ} (hm : Odd m) (hM : Odd M)
    (hl : 2 ≤ 2^l) (hn : 0 < N) (hn' : N < 2*2^l)
    (he : M*sigma 1 m=2^l*(M+1)*m+N) (hsize : 4^l < 2*m.primeFactors.card+1) :
    let j := m.primeFactors.card
    M*sigma 1 m < ((2*j+3)*(2*j+1)+1)^(2^(j*2+1)) := by
  have hj : 2^l ≤ 2*m.primeFactors.card+1 := (Nat.pow_le_pow_left (by decide : 2 ≤ 4) l).trans hsize.le
  apply lt_of_lt_of_le (uniform74 hM hm.pos hm hl hn hn' he)
  apply Nat.pow_le_pow_left
  nlinarith only [hj,Nat.mul_le_mul_right m.primeFactors.card hj]

/- Each prime with odd exponent contributes an independent factor two.
This is the local observation in @sbkoth's note 2038669. -/
set_option maxHeartbeats 750000 in
private lemma odd_blocks74 {m : ℕ} (hm : Odd m) :
    (m.primeFactors.filter (fun p => m.factorization p % 2 = 1)).card ≤
      (sigma 1 m).factorization 2 := by
  let s := m.primeFactors.filter (fun p => m.factorization p % 2 = 1)
  have hsp : 0 < sigma 1 m := by
    rw [sigma_one_apply]
    exact lt_of_lt_of_le hm.pos (single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl _,hm.pos.ne'⟩))
  apply (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hsp.ne').mp
  change 2^s.card ∣ sigma 1 m
  rw [← prod_const,isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.pos.ne']
  apply dvd_trans _ (prod_dvd_prod_of_subset s _ _ (filter_subset _ _))
  apply prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨hp,ho⟩ := mem_filter.mp hp
  have hpo := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  change 2 ∣ sigma 1 (p^m.factorization p)
  rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  have hh : (∑ i ∈ range (m.factorization p+1), p^i) ≡ ∑ _i ∈ range (m.factorization p+1), 1 [MOD 2] := by
    apply Nat.ModEq.sum
    intro i hi
    simpa using (show p ≡ 1 [MOD 2] from Nat.odd_iff.mp hpo).pow i
  simp only [sum_const,card_range,smul_eq_mul,mul_one] at hh
  rw [Nat.dvd_iff_mod_eq_zero]
  change _ % 2 = _ % 2 at hh
  omega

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
private lemma setup89 {n k r : ℕ} (hn : 2 ≤ n) (hev : Even n) (hk : 1≤k)
    (he : sigma 1 n = 2^k*n+r) :
    ∃ m M a : ℕ, Odd m ∧ 3 ≤ m ∧ 1 ≤ a ∧ M+1=2^(a+1) ∧ M%4=3 ∧
      M*sigma 1 m=2^(k-1)*(M+1)*m+r := by
  let a := n.factorization 2
  let m := n / 2^a
  let M := sigma 1 (2^a)
  have ha : 1 ≤ a := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : n ≠ 0)).mp hev.two_dvd
  have hm : Odd m := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega : n ≠ 0))
  have hsplit : 2^a*m=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hM : M+1=2^(a+1) := by
    unfold M
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa using geom_sum_mul_add (1 : ℕ) (a+1)
  have h4 : M%4=3 := by
    have h : 4 ∣ 2^(a+1) := pow_dvd_pow 2 (show 2 ≤ a+1 by omega)
    omega
  have hs : M*sigma 1 m=2^(k-1)*(M+1)*m+r := by
    rw [hM,pow_succ',← mul_assoc,← pow_succ,Nat.sub_add_cancel hk,mul_assoc,hsplit,← he]
    exact (isMultiplicative_sigma.map_mul_of_coprime (hm.coprime_two_left.pow_left a)).symm.trans
      (congrArg _ hsplit)
  refine ⟨m,M,a,hm,?_,ha,hM,h4,hs⟩
  by_contra! h
  have h1 : m=1 := by
    obtain ⟨u,hu⟩ := hm
    omega
  rw [h1,show sigma 1 1=1 from isMultiplicative_sigma.1,mul_one,mul_one] at hs
  have := Nat.le_mul_of_pos_left (M+1) (show 0 < 2^(k-1) by positivity)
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

-- Recover both exponents from the bounds on the remainder (@para1lel #273215).
set_option maxHeartbeats 750000 in
private lemma recover89 {m M S l a r : ℕ} (hm : 3 ≤ m) (ha : 1 ≤ a)
    (hM : M+1 = 2^(a+1)) (hr : 0 < r) (ht : r < 2*2^l)
    (he : M*S = 2^l*(M+1)*m+r) :
    2^l*m < S ∧ Nat.log 2 (S/m) = l ∧
    Nat.log 2 ((2^l*m+2*2^l-1)/(S-2^l*m)+1) = a+1 := by
  have hm0 : 0 < m := by omega
  have hbase := Nat.mul_le_mul_left (2^l) hm
  have hprod : M*S = M*(2^l*m) + (2^l*m+r) := by
    rw [he]
    ring
  have hl : 2^l*m < S := by
    by_contra! h
    have := Nat.mul_le_mul_left M h
    omega
  have hgap : M*(S-2^l*m) = 2^l*m+r := by
    rw [Nat.mul_sub, hprod, Nat.add_sub_cancel_left]
  refine ⟨hl, ?_, ?_⟩
  · apply Nat.log_eq_of_pow_le_of_lt_pow ((Nat.le_div_iff_mul_le hm0).mpr hl.le)
    rw [Nat.div_lt_iff_lt_mul hm0, pow_succ, mul_right_comm]
    have hM3 : 3 ≤ M := by
      have : (2 : ℕ)^2 ≤ 2^(a+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have := Nat.mul_le_mul_right (S-2^l*m) hM3
    omega
  · have hd := Nat.sub_pos_of_lt hl
    have hlo : M ≤ (2^l*m+2*2^l-1)/(S-2^l*m) := by
      rw [Nat.le_div_iff_mul_le hd, hgap]
      omega
    have hhi : (2^l*m+2*2^l-1)/(S-2^l*m) < 2*M := by
      rw [Nat.div_lt_iff_lt_mul hd, mul_assoc, hgap]
      omega
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ (2 : ℕ) (a+1)]
      omega

/- Adapted from `square_of_odd_sigma` in `reductions/oeis-a336701.R1.lean`
by @Air-crypto (#175414), via Wiki #1041905. -/
set_option maxHeartbeats 750000 in
private lemma square_of_odd_sigma {m : ℕ} (hm : Odd m) (hs : Odd (sigma 1 m)) :
    IsSquare m := by
  have hfact (p : ℕ) (hp : p ∈ m.primeFactors) : Even (m.factorization p) := by
    by_contra he
    have hoa := (Nat.even_or_odd (m.factorization p)).resolve_left he
    have hop : Odd p := ((Nat.prime_of_mem_primeFactors hp).eq_two_or_odd').resolve_left (by
      intro heq
      subst p
      exact hm.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have hdiv : 2 ∣ ∑ i ∈ range (m.factorization p + 1), p^i := by
      apply (ZMod.natCast_eq_zero_iff _ 2).1
      push_cast
      simp only [hop.natCast_zmod_two, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_eq_zero_iff _ 2).2 (hoa.add_odd odd_one).two_dvd
    apply hs.not_two_dvd_nat
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.pos.ne']
    simp only [mul_one]
    exact hdiv.trans (dvd_prod_of_mem (fun p => ∑ i ∈ range (m.factorization p + 1), p ^ i) hp)
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
  rw [← pow_two, ← prod_pow]
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm.pos.ne'
    _ = _ := prod_congr rfl (fun p hp => by
      obtain ⟨u, hu⟩ := hfact p hp
      rw [← pow_mul, show m.factorization p / 2 * 2 = m.factorization p by omega])

/- Cattaneo's sum-of-two-squares obstruction, following @baenregod's desk
note #534775 and extended to a square remainder coprime to the modulus. -/
set_option maxHeartbeats 750000 in
private lemma no_sq89 {m M l r : ℕ} (hm : Odd m) (hM : M % 4 = 3)
    (he : M * sigma 1 m = 2^l * (M+1) * m + r) (hr : Odd r) (hl : Even l)
    (hs : IsSquare r) (hc : M.Coprime r) : False := by
  have hE : Even (M+1) := Nat.even_iff.mpr (by omega)
  have hσ : Odd (sigma 1 m) := (Nat.odd_mul.mp (show Odd (M * sigma 1 m) by
    rw [he]
    exact ((hE.mul_left (2^l)).mul_right m).add_odd hr)).2
  obtain ⟨t, ht⟩ := square_of_odd_sigma hm hσ
  obtain ⟨k, rfl⟩ := hl
  obtain ⟨s, rfl⟩ := hs
  have hinv := ZMod.coe_mul_inv_eq_one s (Nat.coprime_mul_iff_left.mp hc.symm).1
  have hz := congrArg (Nat.cast : ℕ → ZMod M) he
  rw [ht, pow_add] at hz
  push_cast at hz
  rw [ZMod.natCast_self, zero_mul, zero_add, mul_one] at hz
  have hsq : IsSquare (-1 : ZMod M) := by
    refine ⟨2^k * (t : ZMod M) * (s : ZMod M)⁻¹, ?_⟩
    calc
      -1 = -((s : ZMod M) * (s : ZMod M)⁻¹)^2 := by rw [hinv, one_pow]
      _ = _ := by linear_combination ((s : ZMod M)⁻¹)^2 * hz
  obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hsq
  have bin (u : ℕ) : u^2 % 4 = 0 ∨ u^2 % 4 = 1 := by
    have := u.mod_lt (by decide : 0 < 4)
    rw [Nat.pow_mod]
    interval_cases u%4 <;> decide
  have hx := bin x
  have hy := bin y
  rw [hxy, Nat.add_mod] at hM
  omega

def H1 : Prop :=
  ∀ m : ℕ, Odd m → 3 ≤ m → IsSquare m →
    let S := sigma 1 m
    let l := Nat.log 2 (S/m)
    let L := 2^l
    let M := 2^Nat.log 2 ((L*m+2*L-1)/(S-L*m)+1)-1
    let r := M*S-L*(M+1)*m
    let j := m.primeFactors.card
    2 ≤ L → M%4=3 → L*m<S →
    (4 ≤ L → 21 ≤ j) → (8 ≤ L → 141 ≤ j ∧ L^5 < 61*(j-13)) →
    M*S < ((2*j+3)*(2*j+1)+1)^(2^(j*2+1)) →
    Odd r → (Even l → IsSquare r → ¬M.Coprime r) → 2*L ≤ r

def H2 : Prop :=
  ∀ m : ℕ, Odd m → 3 ≤ m →
    let S := sigma 1 m
    let l := Nat.log 2 (S/m)
    let L := 2^l
    let M := 2^Nat.log 2 ((L*m+2*L-1)/(S-L*m)+1)-1
    let r := M*S-L*(M+1)*m
    let j := m.primeFactors.card
    2 ≤ L → M%4=3 → L*m<S →
    (4 ≤ L → 21 ≤ j) → (8 ≤ L → 141 ≤ j ∧ L^5 < 61*(j-13)) →
    M*S < ((2*j+3)*(2*j+1)+1)^(2^(j*2+1)) →
    0<r → Even r → (m.primeFactors.filter (fun p => m.factorization p%2=1)).card ≤ l → 2*L ≤ r

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a387423_R1.H1 := by
  intro h1 h2 n hn hev k r hk ht he
  by_cases hz : r=0
  · exact ⟨k,by simpa [hz] using he⟩
  obtain ⟨m,M,a,ho,hm,ha,hM,h4,hs⟩ := setup89 hn hev hk he
  let l := k-1
  have hr : 0<r := by omega
  have hlt : r < 2*2^l := by rw [← pow_succ',show l+1=k by omega];exact ht
  have hMo : Odd M := Nat.odd_iff.mpr (by omega)
  have hl : 2 ≤ 2^l := by
    by_cases hl0 : l=0
    · have hr1 : r=1 := by rw [hl0,pow_zero] at hlt;omega
      subst r
      exact (no_sq89 ho h4 hs odd_one (show Even l by rw [hl0];exact ⟨0,rfl⟩)
        (by exact ⟨1, rfl⟩) (Nat.coprime_one_right _)).elim
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1≤l by omega)
  obtain ⟨hbig,hlog,hMlog⟩ := recover89 hm ha hM hr hlt hs
  obtain ⟨hsize,h21,h141⟩ := support89 ho hbig hl
  have hbound := only74 ho hMo hl hr hlt hs hsize
  have hM' : 2^Nat.log 2 ((2^l*m+2*2^l-1)/(sigma 1 m-2^l*m)+1)-1=M := by
    rw [hMlog,← hM,Nat.add_sub_cancel]
  have hrem : M*sigma 1 m-2^l*(M+1)*m=r := by rw [hs,Nat.add_sub_cancel_left]
  exfalso
  apply hlt.not_ge
  rcases Nat.even_or_odd r with her|hor
  · have hv : (sigma 1 m).factorization 2 ≤ l := by
      by_contra! hh
      have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (sigma_pos 1 m ho.pos.ne').ne').mpr
        (show l+1 ≤ (sigma 1 m).factorization 2 by omega)
      rw [pow_succ'] at hd
      have hd' := dvd_mul_of_dvd_right hd M
      rw [hs] at hd'
      have hx : 2*2^l ∣ 2^l*(M+1)*m := dvd_mul_of_dvd_left
        (by rw [mul_comm 2];exact Nat.mul_dvd_mul_left _ hMo.add_one.two_dvd) _
      exact hlt.not_ge (Nat.le_of_dvd hr ((Nat.dvd_add_right hx).mp hd'))
    specialize h2 m ho hm
    dsimp only at h2
    rw [hlog,hM',hrem] at h2
    exact h2 hl h4 hbig h21 h141 hbound hr her ((odd_blocks74 ho).trans hv)
  · have hodd : Odd (sigma 1 m) := (Nat.odd_mul.mp (show Odd (M*sigma 1 m) by
      rw [hs];exact ((hMo.add_one.mul_left _).mul_right _).add_odd hor)).2
    specialize h1 m ho hm (square_of_odd_sigma ho hodd)
    dsimp only at h1
    rw [hlog,hM',hrem] at h1
    exact h1 hl h4 hbig h21 h141 hbound hor (no_sq89 ho h4 hs hor)

end OMA.R_oeis_a387423_R1_H1_R1

