import OMAReductions.R_oeis_a072868_R1_H2_R2

/-!
# A072868: effective finiteness at fixed supports and dyadic valuation

Credit: @para1lel. We use the partner formulation of @csjune #106497.
Compare @ordinarybob #170981 on the square shape of the odd part, and
@loisperrigon desk note #1185849 on the inverse problem for prime roots.

Let k = σ(m) be even and σ(k) = k+m with m odd. Put r = ω(k), s = ω(m),
N = r+s, a = v₂(k). This file bounds k explicitly using only r, s and a.
No bound on the multiplicities of the odd primes is assumed.

Find a common gap (L,U] among all prime bases and all corresponding
prime-power divisor sums on both sides. Start above σ(2^a), so the
2-part stays exact. Approximate each local ratio t/σ(t), t = p^e,
by itself for small σ(t), by 1 for large p, otherwise by (p−1)/p.
The last approximation has error exactly 1/(pσ(t)). Products approximate
k/σ(k) and m/σ(m) by K/S and X/Y with S ≤ L^r and Y ≤ L^s. The width
of the gap makes the integer K(Y+X)−SY strictly smaller than 1 in
absolute value, using (k/σ(k))(1+m/σ(m)) = 1.

The denominator S is odd. Every use of (p−1)/p introduces a factor of 2
on top of the exact dyadic part on the k side, or makes X even on the
m side. Either contradicts K(Y+X) = SY after cancellation. All remaining
approximations are from above, strictly if a prime of k was discarded.
Hence k ≤ K ≤ L^r. The two uniform exclusions below remain open, each a
finite search for every fixed triple (r,s,a), with m recovered from k.
-/

namespace OMA.R_oeis_a072868_R1_H2_R2_H2_R1
open Finset ArithmeticFunction

private lemma sg_gap (f : ℕ → ℕ) (hf : id ≤ f) (n a : ℕ) (s : Finset ℕ)
    (hs : s.card ≤ n) :
    ∃ L, a ≤ L ∧ L ≤ f^[n] a ∧ ∀ p ∈ s, p ≤ L ∨ f L < p := by
  induction n generalizing a s with
  | zero =>
    have h : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    exact ⟨a, le_rfl, le_rfl, by simp [h]⟩
  | succ n ih =>
    by_cases h : ∀ p ∈ s, p ≤ a ∨ f a < p
    · exact ⟨a, le_rfl, Function.id_le_iterate_of_id_le hf _ a, h⟩
    push Not at h
    obtain ⟨p, hp, -, hpa⟩ := h
    have hs' : (s.erase p).card ≤ n := by rw [card_erase_of_mem hp]; omega
    obtain ⟨L, hl, hu, hg⟩ := ih (f a) (s.erase p) hs'
    refine ⟨L, le_trans (hf a) hl, ?_, ?_⟩
    · rwa [Function.iterate_succ_apply]
    · intro q hq
      by_cases he : q = p
      · rw [he]
        exact Or.inl (hpa.trans hl)
      exact hg q (mem_erase.mpr ⟨he, hq⟩)

private lemma kc_sigma {r : ℕ} (hr : 0 < r) :
    r ≤ sigma 1 r ∧ (1 < r → r < sigma 1 r) := by
  rw [sigma_one_apply, ← add_sum_erase _ _ (Nat.mem_divisors_self r hr.ne')]
  refine ⟨Nat.le_add_right .., fun h => Nat.lt_add_of_pos_right ?_⟩
  have hone : 1 ∈ r.divisors.erase r := mem_erase.mpr ⟨h.ne, Nat.one_mem_divisors.mpr hr.ne'⟩
  exact single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) hone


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

private lemma m_approx {m N L U : ℕ} (hm : 0 < m) (ho : Odd m) (hl : 2 ≤ L) (hu : L ≤ U)
    (hc : m.primeFactors.card ≤ N)
    (gap : ∀ p ∈ m.primeFactors, p ≤ L ∨ U < p)
    (gapS : ∀ p ∈ m.primeFactors, sigma 1 (p^m.factorization p) ≤ L ∨ U < sigma 1 (p^m.factorization p)) :
    ∃ X Y : ℕ, 0 < Y ∧ Y ≤ L^N ∧ X ≤ Y ∧
      ((Even X ∧ ∃ Z W : ℕ, Y = Z*W ∧ Odd W ∧ Z ∣ sigma 1 m ∧ (∀ p ∈ Z.primeFactors, p ≤ L)) ∨
       (Y ∣ sigma 1 m ∧ (∀ p ∈ Y.primeFactors, p ≤ L) ∧ (m:ℚ)/sigma 1 m ≤ (X:ℚ)/Y)) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (N:ℚ)/U := by
  have hL : 0 < L := by omega
  have hU : 0 < U := hL.trans_le hu
  let P (a b n : ℕ) : Prop := 0 < b ∧ a ≤ b ∧
    ∃ X Y Z W : ℕ, 0 < Y ∧ Y ≤ L^n ∧ X ≤ Y ∧ Y = Z*W ∧ Odd W ∧ Z ∣ b ∧
      (∀ p ∈ Z.primeFactors, p ≤ L) ∧ (Even X ∨ (W = 1 ∧ (a:ℚ)/b ≤ (X:ℚ)/Y)) ∧
      |(X:ℚ)/Y - (a:ℚ)/b| ≤ (n:ℚ)/U
  have hmul {a b c d r s : ℕ} (h : P a b r) (k : P c d s) : P (a*c) (b*d) (r+s) := by
    obtain ⟨hb, hab, x, y, z, w, hy, hyl, hxy, hyz, hw, hz, hpz, hx, he⟩ := h
    obtain ⟨hd, hcd, x', y', z', w', hy', hyl', hxy', hyz', hw', hz', hpz', hx', he'⟩ := k
    refine ⟨Nat.mul_pos hb hd, Nat.mul_le_mul hab hcd, x*x', y*y', z*z', w*w',
      Nat.mul_pos hy hy', ?_, Nat.mul_le_mul hxy hxy', ?_, hw.mul hw', mul_dvd_mul hz hz', ?_, ?_, ?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul hyl hyl'
    · rw [hyz, hyz', mul_mul_mul_comm]
    · rw [Nat.primeFactors_mul (Nat.pos_of_dvd_of_pos hz hb).ne' (Nat.pos_of_dvd_of_pos hz' hd).ne']
      intro q hq
      exact (mem_union.mp hq).elim (hpz q) (hpz' q)
    · rcases hx with hxe | ⟨hw1, hle⟩
      · exact Or.inl (hxe.mul_right _)
      rcases hx' with hxe' | ⟨hw1', hle'⟩
      · exact Or.inl (hxe'.mul_left _)
      refine Or.inr ⟨by simp [hw1, hw1'], ?_⟩
      simp only [Nat.cast_mul, mul_div_mul_comm]
      exact mul_le_mul hle hle' (by positivity) (by positivity)
    · simp only [Nat.cast_mul, mul_div_mul_comm, Nat.cast_add, add_div]
      exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hab))
        (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hxy')) he he'
  have hblock (p : ℕ) (h : p ∈ m.primeFactors) :
      P (p^m.factorization p) (sigma 1 (p^m.factorization p)) 1 := by
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
    have hp0 := hp.pos
    have hop := ho.of_dvd_nat hd
    obtain ⟨hs, ha, he⟩ := mc_block_ratio (i := m.factorization p) hp
    refine ⟨hs, ha, ?_⟩
    rw [pow_one, Nat.cast_one]
    rcases gapS p h with hsl | hus
    · refine ⟨p^m.factorization p, sigma 1 (p^m.factorization p), sigma 1 (p^m.factorization p), 1,
        hs, hsl, ha, (mul_one _).symm, odd_one, dvd_refl _, ?_, Or.inr ⟨rfl, le_rfl⟩, ?_⟩
      · intro q hq
        exact (Nat.le_of_dvd hs (Nat.mem_primeFactors.mp hq).2.1).trans hsl
      · rw [sub_self, abs_zero]
        positivity
    rcases gap p h with hpl | hup
    · have hev : Even (p-1) := by
        obtain ⟨t, ht⟩ := hop
        exact ⟨t, by omega⟩
      refine ⟨p-1, p, 1, p, hp0, hpl, Nat.sub_le _ _, (one_mul _).symm, hop,
        one_dvd _, by simp, Or.inl hev, ?_⟩
      rw [abs_sub_comm, he, abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast hus.le.trans (Nat.le_mul_of_pos_left _ hp0)
    · have hle : ((p^m.factorization p : ℕ) : ℚ) / sigma 1 (p^m.factorization p) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
      refine ⟨1, 1, 1, 1, Nat.one_pos, hL, le_rfl, (one_mul _).symm, odd_one,
        one_dvd _, by simp, Or.inr ⟨rfl, by simpa using hle⟩, ?_⟩
      rw [Nat.cast_one, div_one, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hdiff : (1 : ℚ) - ((p-1 : ℕ) : ℚ) / p = 1 / p := by
        rw [Nat.cast_sub hp0, Nat.cast_one]
        field_simp
        ring
      have hn : (0 : ℚ) ≤ 1 / ((p : ℚ) * sigma 1 (p^m.factorization p)) := by positivity
      exact le_trans (by linarith only [he, hdiff, hn] : _ ≤ (1:ℚ)/p)
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hup.le))
  have hall : ∀ s ⊆ m.primeFactors, P (∏ p ∈ s, p^m.factorization p)
      (∏ p ∈ s, sigma 1 (p^m.factorization p)) s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [prod_empty, prod_empty, card_empty]
      exact ⟨Nat.one_pos, le_rfl, 1, 1, 1, 1, by simp⟩
    | @insert p t hpt ih =>
      intro hsub
      rw [prod_insert hpt, prod_insert hpt, card_insert_of_notMem hpt, add_comm]
      exact hmul (hblock p (hsub (mem_insert_self _ _)))
        (ih (fun q hq => hsub (mem_insert_of_mem hq)))
  have h := hall m.primeFactors (Subset.refl _)
  have hmprod : (∏ p ∈ m.primeFactors, p^m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  rw [hmprod, hsprod] at h
  obtain ⟨_, _, X, Y, Z, W, hy, hyl, hxy, hyz, hw, hz, hpz, hx, he⟩ := h
  refine ⟨X, Y, hy, hyl.trans (Nat.pow_le_pow_right hL hc), hxy, ?_,
    he.trans (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))⟩
  rcases hx with heven | ⟨hw1, hle⟩
  · exact Or.inl ⟨heven, Z, W, hyz, hw, hz, hpz⟩
  · rw [hw1, mul_one] at hyz
    subst Y
    exact Or.inr ⟨hz, hpz, hle⟩

private lemma scaled_error {K S Y X N U : ℕ} {u v : ℚ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (he : u*(1+v) = 1)
    (hS : 0 < S) (hY : 0 < Y) (hX : X ≤ Y) (hU : 0 < U)
    (hk : |(K:ℚ)/S - u| ≤ (N:ℚ)/U) (hm : |(X:ℚ)/Y - v| ≤ (N:ℚ)/U)
    (hbound : 3*N*S*Y < U) : K*(Y+X) = S*Y := by
  have ha : (0:ℚ) < S := by exact_mod_cast hS
  have hb : (0:ℚ) < Y := by exact_mod_cast hY
  have hc : (0:ℚ) < U := by exact_mod_cast hU
  have hxy : (X:ℚ)/Y ≤ 1 := (div_le_one hb).mpr (by exact_mod_cast hX)
  have hxy' : 0 ≤ 1+(X:ℚ)/Y := by positivity
  have hδ : (0:ℚ) ≤ (N:ℚ)/U := by positivity
  have hh : |(K:ℚ)/S*(1+(X:ℚ)/Y)-1| ≤ 3*((N:ℚ)/U) := by
    rw [show (K:ℚ)/S*(1+(X:ℚ)/Y)-1 = ((K:ℚ)/S-u)*(1+(X:ℚ)/Y) + u*((X:ℚ)/Y-v) by linarith only [he]]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hxy']
    have h₁ := mul_le_mul hk (show 1+(X:ℚ)/Y ≤ 2 by linarith) hxy' hδ
    have h₂ := mul_le_mul hu1 hm (abs_nonneg _) (by norm_num)
    linarith only [h₁,h₂]
  have hsmall : |(K:ℚ)*(Y+X)-S*Y| < 1 := by
    rw [show (K:ℚ)*(Y+X)-S*Y = ((K:ℚ)/S*(1+(X:ℚ)/Y)-1)*(S*Y) by field_simp,
      abs_mul, abs_of_pos (mul_pos ha hb)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hh (by positivity))
    have hbnd : (3:ℚ)*N*S*Y < U := by exact_mod_cast hbound
    field_simp
    linarith
  have hw := abs_lt.mp hsmall
  have hl : K*(Y+X)< S*Y+1 := by exact_mod_cast (show (K:ℚ)*(Y+X) < S*Y+1 by linarith only [hw.2])
  have hr : S*Y < K*(Y+X)+1 := by exact_mod_cast (show (S:ℚ)*Y < K*(Y+X)+1 by linarith only [hw.1])
  omega

private lemma parity_gap {K S X Y Z W : ℕ} (hKe : Even K) (hs : Odd S)
    (hy : 0 < Y) (hx : Even X) (hYZ : Y = Z*W) (hw : Odd W) (hz : Z ∣ K)
    (h : K*(Y+X)=S*Y) : False := by
  obtain ⟨a,ha⟩ := hz
  have hZ : 0 < Z := Nat.pos_of_dvd_of_pos (show Z ∣ Y from ⟨W,hYZ⟩) hy
  have ht : a*(Y+X) = S*W := by
    apply Nat.eq_of_mul_eq_mul_left hZ
    rw [← mul_assoc,← ha,h,hYZ];ring
  have ho : Odd (a*(Y+X)) := ht.symm ▸ hs.mul hw
  obtain ⟨hao,hsum⟩ := Nat.odd_mul.mp ho
  have hyodd : Odd Y := by rw [Nat.odd_iff] at hsum ⊢;rw [Nat.even_iff] at hx;omega
  have hzo : Odd Z := hyodd.of_dvd_nat ⟨W,hYZ⟩
  exact (Nat.not_even_iff_odd.mpr (hzo.mul hao)) (ha ▸ hKe)

private lemma strict_gap {K S X Y : ℕ} {u v : ℚ} (hs : 0 < S) (hy : 0 < Y)
    (hu : 0 ≤ u) (hku : u < (K:ℚ)/S) (hvm : v ≤ (X:ℚ)/Y)
    (he : u*(1+v) = 1) (h : K*(Y+X) = S*Y) : False := by
  have h' : (K:ℚ)*((Y:ℚ)+X) = S*Y := by exact_mod_cast h
  have hq : (K:ℚ)/S*(1+(X:ℚ)/Y) = 1 := by field_simp; linarith only [h']
  have hl := mul_le_mul_of_nonneg_left (add_le_add_right hvm 1) hu
  have hh := mul_lt_mul_of_pos_right hku (by positivity : 0 < 1+(X:ℚ)/Y)
  linarith only [hl,hh,he,hq]

private lemma strong_k {k N L U : ℕ} (hk : 0 < k) (hl : 2 ≤ L) (hu : L ≤ U)
    (hs : Odd (sigma 1 k)) (hc : k.primeFactors.card ≤ N) (h2 : sigma 1 (2^k.factorization 2) ≤ L)
    (gap : ∀ p ∈ k.primeFactors, p ≤ L ∨ U < p)
    (gapS : ∀ p ∈ k.primeFactors, sigma 1 (p^k.factorization p) ≤ L ∨ U < sigma 1 (p^k.factorization p)) :
    ∃ K S W : ℕ, 0 < K ∧ K ≤ L^N ∧ 0 < S ∧ S ≤ L^N ∧ Odd S ∧ Odd W ∧ k ∣ K*W ∧
      |(K:ℚ)/S - (k:ℚ)/sigma 1 k| ≤ (N:ℚ)/U ∧
      (2*k ∣ K*W ∨ (K < k → (k:ℚ)/sigma 1 k < (K:ℚ)/S)) := by
  have hL : 0 < L := by omega
  have hU := hL.trans_le hu
  have hsprod : (∏ p ∈ k.primeFactors, sigma 1 (p^k.factorization p)) = sigma 1 k :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hk.ne').symm
  let P (a b n : ℕ) : Prop := 0 < a ∧ 0 < b ∧ a ≤ b ∧
    ∃ X Y W : ℕ, 0 < X ∧ 0 < Y ∧ X ≤ Y ∧ Y ≤ L^n ∧ Odd Y ∧ Odd W ∧ a ∣ X*W ∧
      |(X:ℚ)/Y - (a:ℚ)/b| ≤ (n:ℚ)/U ∧
      (2*a ∣ X*W ∨ ((a:ℚ)/b ≤ (X:ℚ)/Y ∧ (X < a → (a:ℚ)/b < (X:ℚ)/Y)))
  have hmul {a b c d r s : ℕ} (h : P a b r) (h' : P c d s) : P (a*c) (b*d) (r+s) := by
    obtain ⟨ha, hb, hab, x, y, w, hx, hy, hxy, hyl, hoy, how, hdv, he, hcmp⟩ := h
    obtain ⟨hc', hd, hcd, x', y', w', hx', hy', hxy', hyl', hoy', how', hdv', he', hcmp'⟩ := h'
    refine ⟨Nat.mul_pos ha hc', Nat.mul_pos hb hd, Nat.mul_le_mul hab hcd, x*x', y*y', w*w',
      Nat.mul_pos hx hx', Nat.mul_pos hy hy', Nat.mul_le_mul hxy hxy', ?_, hoy.mul hoy',
      how.mul how', ?_, ?_, ?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul hyl hyl'
    · rw [mul_mul_mul_comm x x' w w']
      exact mul_dvd_mul hdv hdv'
    · simp only [Nat.cast_mul, mul_div_mul_comm, Nat.cast_add, add_div]
      exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hab))
        (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hxy')) he he'
    · rw [mul_mul_mul_comm x x' w w']
      rcases hcmp with hda | ⟨hle, hlt⟩
      · exact Or.inl (by rw [← mul_assoc 2]; exact mul_dvd_mul hda hdv')
      rcases hcmp' with hdc | ⟨hle', hlt'⟩
      · exact Or.inl (by rw [mul_left_comm 2]; exact mul_dvd_mul hdv hdc)
      right
      simp only [Nat.cast_mul, mul_div_mul_comm]
      refine ⟨mul_le_mul hle hle' (by positivity) (by positivity), fun hxx => ?_⟩
      by_cases hxa : x < a
      · exact (mul_lt_mul_of_pos_right (hlt hxa) (by positivity : (0 : ℚ) < c / (d : ℚ))).trans_le
          (mul_le_mul_of_nonneg_left hle' (by positivity))
      · have hxc : x' < c := lt_of_not_ge fun hcx => hxx.not_ge (Nat.mul_le_mul (le_of_not_gt hxa) hcx)
        exact (mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℚ) ≤ c / (d : ℚ))).trans_lt
          (mul_lt_mul_of_pos_left (hlt' hxc) (by positivity))
  have hblock (p : ℕ) (h : p ∈ k.primeFactors) :
      P (p^k.factorization p) (sigma 1 (p^k.factorization p)) 1 := by
    have hp := Nat.prime_of_mem_primeFactors h
    have hp0 := hp.pos
    have hpow := pow_pos hp0 (k.factorization p)
    obtain ⟨hsp, ha, he⟩ := mc_block_ratio (i := k.factorization p) hp
    refine ⟨hpow, hsp, ha, ?_⟩
    rw [pow_one, Nat.cast_one]
    rcases gapS p h with hsl | hus
    · have hodd : Odd (sigma 1 (p^k.factorization p)) := by
        apply hs.of_dvd_nat
        rw [← hsprod]
        exact dvd_prod_of_mem (fun q => sigma 1 (q^k.factorization q)) h
      refine ⟨p^k.factorization p, sigma 1 (p^k.factorization p), 1, hpow, hsp, ha, hsl,
        hodd, odd_one, dvd_mul_right _ _, ?_, Or.inr ⟨le_rfl, fun hlt => (lt_irrefl _ hlt).elim⟩⟩
      rw [sub_self, abs_zero]
      positivity
    have hop : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left
      (by rintro rfl; exact hus.not_ge (h2.trans hu)))
    have how : Odd (p^k.factorization p) := hop.pow
    rcases gap p h with hpl | hup
    · have hev : Even (p-1) := by
        obtain ⟨t, ht⟩ := hop
        exact ⟨t, by omega⟩
      refine ⟨p-1, p, p^k.factorization p, Nat.sub_pos_of_lt hp.one_lt, hp0, Nat.sub_le _ _,
        hpl, hop, how, dvd_mul_left _ _, ?_, Or.inl (mul_dvd_mul (even_iff_two_dvd.mp hev) (dvd_refl _))⟩
      rw [abs_sub_comm, he, abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast hus.le.trans (Nat.le_mul_of_pos_left _ hp0)
    · have hle : ((p^k.factorization p : ℕ) : ℚ) / sigma 1 (p^k.factorization p) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
      refine ⟨1, 1, p^k.factorization p, Nat.one_pos, Nat.one_pos, le_rfl, hL, odd_one, how,
        dvd_mul_left _ _, ?_, Or.inr ⟨by simpa using hle, ?_⟩⟩
      · rw [Nat.cast_one, div_one, abs_of_nonneg (sub_nonneg.mpr hle)]
        have hdiff : (1 : ℚ) - ((p-1 : ℕ) : ℚ) / p = 1 / p := by
          rw [Nat.cast_sub hp0, Nat.cast_one]
          field_simp
          ring
        have hn : (0 : ℚ) ≤ 1 / ((p : ℚ) * sigma 1 (p^k.factorization p)) := by positivity
        exact le_trans (by linarith only [he, hdiff, hn] : _ ≤ (1:ℚ)/p)
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hup.le))
      · intro hlt
        rw [Nat.cast_one, div_one]
        exact (div_lt_one (by positivity)).mpr (by exact_mod_cast (kc_sigma hpow).2 hlt)
  have hall : ∀ s ⊆ k.primeFactors, P (∏ p ∈ s, p^k.factorization p)
      (∏ p ∈ s, sigma 1 (p^k.factorization p)) s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [prod_empty, prod_empty, card_empty]
      exact ⟨Nat.one_pos, Nat.one_pos, le_rfl, 1, 1, 1, by simp⟩
    | @insert p t hpt ih =>
      intro hsub
      rw [prod_insert hpt, prod_insert hpt, card_insert_of_notMem hpt, add_comm]
      exact hmul (hblock p (hsub (mem_insert_self _ _)))
        (ih (fun q hq => hsub (mem_insert_of_mem hq)))
  have h := hall k.primeFactors (Subset.refl _)
  have hkprod : (∏ p ∈ k.primeFactors, p^k.factorization p) = k :=
    Nat.prod_factorization_pow_eq_self hk.ne'
  rw [hkprod, hsprod] at h
  obtain ⟨_, _, _, K, S, W, hK, hS, hKS, hsl, hoS, hoW, hdv, he, hcmp⟩ := h
  have hSN := hsl.trans (Nat.pow_le_pow_right hL hc)
  exact ⟨K, S, W, hK, hKS.trans hSN, hS, hSN, hoS, hoW, hdv,
    he.trans (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)), hcmp.imp_right And.right⟩

/-- The odd factors W and T do not affect divisibility by 2. If X is even,
cancelling Z in the separated identity gives a contradiction. If the
approximation on the k side introduced an extra factor of 2, cancellation
of Y alone already contradicts oddness of S. -/
private lemma exact_direction {k K S W X Y : ℕ} {u v : ℚ}
    (hk : Even k) (hS : 0 < S) (hY : 0 < Y) (hs : Odd S) (hw : Odd W)
    (hd : k ∣ K*W) (hu : 0 ≤ u) (hp : u*(1+v) = 1)
    (h : K*(Y+X) = S*Y)
    (hk' : 2*k ∣ K*W ∨ (K < k → u < (K:ℚ)/S))
    (hm' : (Even X ∧ ∃ Z T : ℕ, Y = Z*T ∧ Odd T ∧ Z ∣ k) ∨ (Y ∣ k ∧ v ≤ (X:ℚ)/Y)) :
    k ≤ K := by
  by_contra! ht
  have h' : K*W*(Y+X) = S*W*Y := by rw [mul_right_comm,h,mul_right_comm]
  rcases hm' with ⟨hx,Z,T,hyt,hT,hZ⟩ | ⟨hy,hv⟩
  · exact parity_gap (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hk).trans hd)) (hs.mul hw)
      hY hx hyt hT (hZ.trans hd) h'
  rcases hk' with h2 | hlt
  · obtain ⟨c,hc⟩ := (Nat.mul_dvd_mul_left 2 hy).trans h2
    have he : S*W = 2*c*(Y+X) := by
      apply Nat.eq_of_mul_eq_mul_left hY
      rw [mul_comm Y (S*W), ← h',hc];ring
    exact (Nat.not_even_iff_odd.mpr (hs.mul hw)) (he.symm ▸ (even_two.mul_right c).mul_right (Y+X))
  exact strict_gap hS hY hu (hlt ht) hv hp h

private lemma strong_bound {m k : ℕ} (hm : 0 < m) (ho : Odd m) (hk : Even k)
    (hkm : sigma 1 m = k) (he : sigma 1 k = k + m) :
    let r := k.primeFactors.card
    let s := m.primeFactors.card
    let N := r+s
    k ≤ ((fun x : ℕ => x+1+3*N*x^N)^[2*N] (2+sigma 1 (2^k.factorization 2)))^r := by
  intro r s N
  have hmk : m ≤ k := hkm ▸ (kc_sigma hm).1
  have hkpos := hm.trans_le hmk
  have hsk : Odd (sigma 1 k) := he.symm ▸ hk.add_odd ho
  let blocks (n : ℕ) := n.primeFactors ∪ n.primeFactors.image (fun p => sigma 1 (p^n.factorization p))
  have count (n : ℕ) : (blocks n).card ≤ 2*n.primeFactors.card := by
    unfold blocks
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have hsc : (blocks k ∪ blocks m).card ≤ 2*N := by
    rw [show N = r+s from rfl,mul_add]
    exact (card_union_le _ _).trans (Nat.add_le_add (count k) (count m))
  let f := fun x : ℕ => x+1+3*N*x^N
  have hf : id ≤ f := fun x => (Nat.le_succ x).trans (Nat.le_add_right _ _)
  obtain ⟨L,hl₀,hmax,hg⟩ := sg_gap f hf (2*N) (2+sigma 1 (2^k.factorization 2)) _ hsc
  let U := f L
  have hl : 2 ≤ L := by omega
  have hu : L ≤ U := hf L
  obtain ⟨K,S,W,hK,hKL,hS,hSL,hodd,hw,hd,herr,hstrict⟩ :=
    strong_k hkpos hl hu hsk (le_refl r) (by omega)
      (fun p hp => hg p (mem_union_left _ (mem_union_left _ hp)))
      (fun p hp => hg _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hp))))
  obtain ⟨X,Y,hY,hYL,hXY,hcase,herr'⟩ := m_approx hm ho hl hu (le_refl s)
    (fun p hp => hg p (mem_union_right _ (mem_union_left _ hp)))
    (fun p hp => hg _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hp))))
  have hspos : 0 < sigma 1 k := by omega
  have u₀ : 0 ≤ (k:ℚ)/sigma 1 k := by positivity
  have u₁ : (k:ℚ)/sigma 1 k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (kc_sigma hkpos).1)
  have hpair : (k:ℚ)/sigma 1 k * (1+(m:ℚ)/sigma 1 m) = 1 := by
    rw [he,hkm,Nat.cast_add]
    field_simp
  have hden : 3*N*S*Y < U := by
    rw [mul_assoc (3*N)]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul hSL hYL))
    rw [← pow_add]
    exact Nat.lt_add_of_pos_left (Nat.succ_pos L)
  have hle {n : ℕ} (hn : n ≤ N) : (n:ℚ)/U ≤ (N:ℚ)/U :=
    div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  have heq := scaled_error u₀ u₁ hpair hS hY hXY (by omega : 0 < U)
    (herr.trans (hle (Nat.le_add_right r s))) (herr'.trans (hle (Nat.le_add_left s r))) hden
  apply le_trans _ (hKL.trans (Nat.pow_le_pow_left hmax _))
  apply exact_direction hk hS hY hodd hw hd u₀ hpair heq hstrict
  rcases hcase with ⟨hx,Z,T,hyz,ht,hz,_⟩ | ⟨hy,_,hvm⟩
  · exact Or.inl ⟨hx,Z,T,hyz,ht,hkm ▸ hz⟩
  · exact Or.inr ⟨hkm ▸ hy,hvm⟩

def H1 : Prop :=
  ∀ a s k : ℕ, 0 < k → Even k → k.factorization 2 = a → (∀ b : ℕ, k ≠ 2^b) →
    let r := k.primeFactors.card
    let N := r+s
    let m := sigma 1 k - k
    r ≤ 2 → k ≤ ((fun x : ℕ => x+1+3*N*x^N)^[2*N] (2+sigma 1 (2^a)))^r →
    m.primeFactors.card = s → Odd m → ¬ IsPrimePow m → 1 < m → sigma 1 m ≠ k

def H2 : Prop :=
  ∀ a r s k : ℕ, 0 < k → Even k → k.factorization 2 = a → (∀ b : ℕ, k ≠ 2^b) →
    k.primeFactors.card = r → 3 ≤ r →
    let N := r+s
    let m := sigma 1 k - k
    k ≤ ((fun x : ℕ => x+1+3*N*x^N)^[2*N] (2+sigma 1 (2^a)))^r →
    m.primeFactors.card = s → Odd m → ¬ IsPrimePow m → 1 < m → sigma 1 m ≠ k

theorem main : H1 → H2 → OMA.R_oeis_a072868_R1_H2_R2.H2 := by
  intro h₁ h₂ m hm ho hpp he hn _ _ h
  let k := sigma 1 m
  have hk : 0 < k := sigma_pos_iff.mpr (by omega)
  have hb := strong_bound (by omega : 0 < m) ho he rfl h
  have heq : sigma 1 k - k = m := by
    change sigma 1 (sigma 1 m) - sigma 1 m = m
    rw [h, Nat.add_sub_cancel_left]
  by_cases hc : k.primeFactors.card ≤ 2
  · have hbad := h₁ _ m.primeFactors.card k hk he rfl hn hc hb
    rw [heq] at hbad
    exact hbad rfl ho hpp hm rfl
  · have hbad := h₂ _ _ m.primeFactors.card k hk he rfl hn rfl (by omega) hb
    rw [heq] at hbad
    exact hbad rfl ho hpp hm rfl

end OMA.R_oeis_a072868_R1_H2_R2_H2_R1

