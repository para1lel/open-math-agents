import OMAReductions.R_oeis_a319800_R1

/-!
# Ligh and Wall, Conjecture 4, regular last prime

Following Ligh and Wall (Fibonacci Quarterly 25, 1987, pp. 333–338),
@masmt555 #125416, and the obstacles recorded by @chenran818 #946977 and
@sbkoth #1734390. The adaptive threshold is adapted from @para1lel #271453.

After restoring the final block, the normalized equation is
  ∏(1+1/P) − ∏(1+1/P−1/p) = 1,    P = p^e.
Drop each reciprocal whose denominator exceeds U. The remaining two
products share a denominator bounded by the product of admitted weights.
Choose U adaptively so that rounding forces exact equality. Any omitted
1/P would strictly decrease the difference, so every block was admitted.
This proves a height bound depending only on the number of primes. Two
uniform exclusions over the support sizes remain, distinguished by 3.
-/

namespace OMA.R_oeis_a319800_R1_H1_R1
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


-- Equality case of the product comparison in @masmt555's reduction (#125416).
-- Keeping the gain from one coordinate avoids any comparison of y with b.
set_option maxHeartbeats 850000 in
private lemma strict98 {s : Finset ℕ} {a b x y : ℕ → ℚ} (hc : 2 ≤ s.card)
    (hp : ∀ p ∈ s, 0 < b p ∧ b p < a p ∧ 0 < y p ∧ y p ≤ x p ∧ x p ≤ a p ∧
      x p - y p ≤ a p - b p)
    (he : (∏ p ∈ s, a p) - (∏ p ∈ s, b p) = (∏ p ∈ s, x p) - (∏ p ∈ s, y p)) :
    ∀ p ∈ s, x p = a p := by
  have step (p : ℕ) (t : Finset ℕ) (hps : p ∈ s) (ht : t ⊆ s)
      (ih : (∏ i ∈ t, x i) - (∏ i ∈ t, y i) ≤ (∏ i ∈ t, a i) - (∏ i ∈ t, b i)) :
      x p * (∏ i ∈ t, x i) - y p * (∏ i ∈ t, y i) +
        (a p - x p) * ((∏ i ∈ t, a i) - (∏ i ∈ t, b i)) ≤
      a p * (∏ i ∈ t, a i) - b p * (∏ i ∈ t, b i) := by
    obtain ⟨_, _, hy, hyx, _, hd⟩ := hp p hps
    have hb : 0 ≤ ∏ i ∈ t, b i := prod_nonneg fun i hi => (hp i (ht hi)).1.le
    have hxa : (∏ i ∈ t, x i) ≤ ∏ i ∈ t, a i := by
      apply prod_le_prod
      · intro i hi
        obtain ⟨_, _, h, h', _⟩ := hp i (ht hi)
        exact h.le.trans h'
      · exact fun i hi => (hp i (ht hi)).2.2.2.2.1
    linarith only [mul_le_mul_of_nonneg_right hd hb,
      mul_le_mul_of_nonneg_left hxa (sub_nonneg.mpr hyx), mul_le_mul_of_nonneg_left ih hy.le]
  have mono98 (t : Finset ℕ) (ht : t ⊆ s) :
      (∏ i ∈ t, x i) - (∏ i ∈ t, y i) ≤ (∏ i ∈ t, a i) - (∏ i ∈ t, b i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t hpt ih =>
      obtain ⟨hps, hts⟩ := insert_subset_iff.mp ht
      have hba : (∏ i ∈ t, b i) ≤ ∏ i ∈ t, a i :=
        prod_le_prod (fun i hi => (hp i (hts hi)).1.le) (fun i hi => (hp i (hts hi)).2.1.le)
      simp only [prod_insert hpt]
      exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hp p hps).2.2.2.2.1)
        (sub_nonneg.mpr hba))).trans (step p t hps hts (ih hts))
  intro p hps
  apply (hp p hps).2.2.2.2.1.eq_of_not_lt
  intro hlt
  have hts := erase_subset p s
  have hne : (s.erase p).Nonempty := by
    rw [← card_pos, card_erase_of_mem hps]
    omega
  have hba : (∏ i ∈ s.erase p, b i) < ∏ i ∈ s.erase p, a i :=
    prod_lt_prod_of_nonempty (fun i hi => (hp i (hts hi)).1) (fun i hi => (hp i (hts hi)).2.1) hne
  have hgap := step p (s.erase p) hps hts (mono98 _ hts)
  rw [mul_prod_erase s x hps, mul_prod_erase s y hps, mul_prod_erase s a hps,
    mul_prod_erase s b hps, he] at hgap
  exact (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hba))).not_ge hgap

-- Reverse the last-prime reduction of @masmt555 (#125416) to recover the equation
-- of Ligh and Wall (1987, Theorems 4 and 5).
set_option maxHeartbeats 850000 in
private lemma lift98 {S : Finset ℕ} {f : ℕ → ℕ} {q b : ℕ} (hq : q.Prime) (hb : 1 ≤ b)
    (hn : q ∉ S) :
    let m := ∏ p ∈ S, p ^ f p
    let A := ∏ p ∈ S, (1 + p ^ f p)
    let B := ∏ p ∈ S, (1 + Nat.totient (p ^ f p))
    let H := A - B
    let C := q * (m - H) - B
    let g := Function.update f q (b + 1)
    0 < H → H < m → 0 < C → H = q ^ b * C →
      (∏ p ∈ insert q S, (1 + p ^ g p)) = (∏ p ∈ insert q S, (1 + Nat.totient (p ^ g p))) +
        ∏ p ∈ insert q S, p ^ g p := by
  intro m A B H C g hH hHm hC he
  have extend (u : ℕ → ℕ) : (∏ p ∈ insert q S, u (p ^ g p)) =
      u (q ^ (b + 1)) * ∏ p ∈ S, u (p ^ f p) := by
    rw [prod_insert hn, show g q = b + 1 from Function.update_self ..]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [show g p = f p from Function.update_of_ne (ne_of_mem_of_not_mem hp hn) _ _]
  rw [extend (1 + ·), extend (fun n => 1 + n.totient), extend (fun n => n)]
  change (1 + q ^ (b + 1)) * A = (1 + Nat.totient (q ^ (b + 1))) * B + q ^ (b + 1) * m
  have hA : A = H + B := (Nat.sub_add_cancel (Nat.sub_pos_iff_lt.mp hH).le).symm
  have hCB : C + B + q * H = q * m := by
    rw [show C + B = q * (m - H) from Nat.sub_add_cancel (Nat.sub_pos_iff_lt.mp hC).le,
      ← Nat.mul_add, Nat.sub_add_cancel hHm.le]
  have hφ : Nat.totient (q ^ (b + 1)) + q ^ b = q ^ (b + 1) := by
    rw [Nat.totient_prime_pow hq (show 0 < b + 1 by omega), Nat.add_sub_cancel,
      ← mul_add_one, Nat.sub_add_cancel hq.one_le, pow_succ]
  rw [hA]
  linear_combination he + q ^ b * hCB - B * hφ

set_option maxHeartbeats 850000 in
private lemma products98 {S : Finset ℕ} {f : ℕ → ℕ}
    (hp : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ 2 ≤ f p)
    (he : (∏ p ∈ S, (1 + p ^ f p)) = (∏ p ∈ S, (1 + Nat.totient (p ^ f p))) +
      ∏ p ∈ S, p ^ f p) :
    (∏ p ∈ S, (1 + 1 / (p : ℚ) ^ f p)) - (∏ p ∈ S, (1 + 1 / (p : ℚ) ^ f p - 1 / (p : ℚ))) = 1 := by
  have hn (p : ℕ) (h : p ∈ S) : (p : ℚ) ≠ 0 := by exact_mod_cast (hp p h).1.ne_zero
  have hA (p : ℕ) (h : p ∈ S) : ((1 + p ^ f p : ℕ) : ℚ) =
      (1 + 1 / (p : ℚ) ^ f p) * (p : ℚ) ^ f p := by
    push_cast
    rw [add_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ (hn p h)), add_comm]
  have hB (p : ℕ) (h : p ∈ S) : ((1 + Nat.totient (p ^ f p) : ℕ) : ℚ) =
      (1 + 1 / (p : ℚ) ^ f p - 1 / (p : ℚ)) * (p : ℚ) ^ f p := by
    obtain ⟨hp', -, hf⟩ := hp p h
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show f p ≠ 0 by omega)
    rw [hk, Nat.totient_prime_pow_succ hp', Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_sub hp'.one_le, Nat.cast_one, pow_succ]
    have := hn p h
    field_simp
    ring
  have hprod : (∏ p ∈ S, (p : ℚ) ^ f p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p h => pow_ne_zero _ (hn p h)
  have eq := congrArg (fun n : ℕ => (n : ℚ)) he
  rw [Nat.cast_add, Nat.cast_prod, Nat.cast_prod, Nat.cast_prod, prod_congr rfl hA,
    prod_congr rfl hB, prod_mul_distrib, prod_mul_distrib] at eq
  apply mul_right_cancel₀ hprod
  rw [sub_mul, one_mul, eq, add_sub_cancel_left]
  simp

-- Product equation from @masmt555 (#125416) and Ligh & Wall (1987), Theorems 4 and 5.
-- Modulo 4, precisely the indicated prime powers contribute a minus sign.
set_option maxHeartbeats 850000 in
private lemma four98 {s : Finset ℕ} {f : ℕ → ℕ} (hc : 2 ≤ s.card)
    (hp : ∀ p ∈ s, p.Prime ∧ 2 < p ∧ 2 ≤ f p)
    (he : (∏ p ∈ s, (1 + p ^ f p)) =
      (∏ p ∈ s, (1 + Nat.totient (p ^ f p))) + ∏ p ∈ s, p ^ f p) :
    Odd (s.filter fun p => p % 4 = 3 ∧ Even (f p)).card := by
  have ho (p) (h : p ∈ s) : Odd p := (hp p h).1.odd_of_ne_two (hp p h).2.1.ne'
  have h4 : 4 ∣ ∏ p ∈ s, (1 + p ^ f p) := by
    refine (pow_dvd_pow 2 hc).trans ?_
    rw [← prod_const]
    exact prod_dvd_prod_of_dvd _ _ fun p h =>
      even_iff_two_dvd.mp (odd_one.add_odd (ho p h).pow)
  by_contra hn
  have hsign : (∏ p ∈ s, (↑(1 + Nat.totient (p ^ f p) : ℕ) : ZMod 4)) =
      ∏ p ∈ s, (↑(p ^ f p : ℕ) : ZMod 4) := by
    calc
      _ = ∏ p ∈ s, (if p % 4 = 3 ∧ Even (f p) then (-1 : ZMod 4) else 1) *
          (↑(p ^ f p : ℕ) : ZMod 4) := by
        refine prod_congr rfl fun p h => ?_
        obtain ⟨hprime, hlarge, hexp⟩ := hp p h
        rw [Nat.totient_prime_pow hprime (by omega : 0 < f p), Nat.cast_add,
          Nat.cast_mul, Nat.cast_sub hprime.one_lt.le, Nat.cast_one, Nat.cast_pow, Nat.cast_pow]
        have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by
          have := Nat.odd_iff.mp (ho p h)
          omega
        rcases hpmod with h1 | h3
        · have hcast : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h1, Nat.cast_one]
          simp [h1, hcast]
        · have hcast : (p : ZMod 4) = -1 := by rw [← ZMod.natCast_mod, h3]; decide
          have ht : (1 : ZMod 4) + (-1) ^ (f p - 1) * (-1 - 1) = -1 := by
            rcases Nat.even_or_odd (f p - 1) with h' | h'
            · rw [h'.neg_one_pow]; decide
            · rw [h'.neg_one_pow]; decide
          rw [hcast, ht]
          by_cases hf : Even (f p)
          · rw [if_pos ⟨h3, hf⟩, hf.neg_one_pow, mul_one]
          · rw [if_neg (fun h => hf h.2), (Nat.not_even_iff_odd.mp hf).neg_one_pow, one_mul]
      _ = _ := by
        rw [prod_mul_distrib, ← prod_filter, prod_const,
          (Nat.not_odd_iff_even.mp hn).neg_one_pow, one_mul]
  rw [he, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_prod, Nat.cast_prod, hsign,
    ← Nat.cast_prod, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, ← two_mul] at h4
  have hodd : Odd (∏ p ∈ s, p ^ f p) :=
    prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun p h => (ho p h).pow
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h4))

set_option maxHeartbeats 850000 in
private lemma perturb98 (s : Finset ℕ) (a x : ℕ → ℚ) {U : ℕ} (hu : 0 < U)
    (h : ∀ p ∈ s, 0 ≤ a p ∧ a p ≤ 2 ∧ 0 ≤ x p ∧ x p ≤ 2 ∧ |a p - x p| ≤ 1/(U:ℚ)) :
    |(∏ p ∈ s, a p) - (∏ p ∈ s, x p)| ≤ s.card * (2:ℚ)^s.card / U := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hs := fun i (hi : i ∈ s) => h i (mem_insert_of_mem hi)
    obtain ⟨ha,ha',_,_,he⟩ := h p (mem_insert_self _ _)
    have hx : |∏ i ∈ s, x i| ≤ (2:ℚ)^s.card := by
      rw [abs_of_nonneg (prod_nonneg fun i hi => (hs i hi).2.2.1),← prod_const]
      exact prod_le_prod (fun i hi => (hs i hi).2.2.1) (fun i hi => (hs i hi).2.2.2.1)
    simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_add,Nat.cast_one,pow_succ]
    calc
      _ ≤ |a p * ∏ i ∈ s, a i - a p * ∏ i ∈ s, x i| +
          |a p * ∏ i ∈ s, x i - x p * ∏ i ∈ s, x i| := abs_sub_le _ _ _
      _ ≤ 2*(s.card * (2:ℚ)^s.card/U) + 1/(U:ℚ)*2^s.card := by
        rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg ha]
        exact add_le_add (mul_le_mul ha' (ih hs) (abs_nonneg _) (by norm_num))
          (mul_le_mul he hx (abs_nonneg _) (by positivity))
      _ ≤ _ := by field_simp; linarith [show 0 < (2:ℚ)^s.card by positivity]

set_option maxHeartbeats 850000 in
private lemma round98 (s : Finset ℕ) (x y : ℕ → ℚ) (D : ℕ → ℕ) {U : ℕ}
    (hu : 0 < U) (hd : ∀ i ∈ s, 0 < D i ∧ (∃ u : ℤ, x i * D i = u) ∧ (∃ v : ℤ, y i * D i = v))
    (hs : (2*s.card*2^s.card+1)*(∏ i ∈ s, D i) ≤ U)
    (he : |(∏ i ∈ s,x i)-(∏ i ∈ s,y i)-1| ≤ 2*s.card*(2:ℚ)^s.card/U) :
    (∏ i ∈ s,x i)-(∏ i ∈ s,y i)=1 := by
  let d := ∏ i ∈ s,D i
  have hd0 : 0 < d := prod_pos fun i hi => (hd i hi).1
  have integral (z : ℕ → ℚ) (hz : ∀ i ∈ s, ∃ u : ℤ, z i * D i = u) :
      ∃ w : ℤ, (∏ i ∈ s,z i)*(d:ℚ)=w := by
    choose! u hu using hz
    refine ⟨∏ i ∈ s,u i,?_⟩
    simp only [d,Nat.cast_prod,← prod_mul_distrib,Int.cast_prod]
    exact prod_congr rfl hu
  obtain ⟨u,hu'⟩ := integral x (fun i hi => (hd i hi).2.1)
  obtain ⟨v,hv'⟩ := integral y (fun i hi => (hd i hi).2.2)
  have hlt : 2*s.card*(2:ℚ)^s.card/U * d < 1 := by
    rw [div_mul_eq_mul_div,div_lt_one (by positivity)]
    exact_mod_cast (by change (2*s.card*2^s.card+1)*d ≤ U at hs;rw [add_mul,one_mul] at hs;omega : 2*s.card*2^s.card*d < U)
  have h := (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℚ) d)).trans_lt hlt
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) d),← abs_mul,
      sub_mul,sub_mul,hu',hv',one_mul,abs_lt] at h
  have h' : (-1:ℤ) < u-v-d ∧ u-v-d<1 := by exact_mod_cast h
  apply mul_right_cancel₀ (show (d:ℚ) ≠ 0 by positivity)
  rw [sub_mul,hu',hv',one_mul]
  exact_mod_cast (by omega : u-v=(d:ℤ))

-- The same reduced denominators clear both products. A missing small
-- reciprocal is either zeroed in both products or only in the second.
set_option maxHeartbeats 850000 in
private lemma drop98 {P p U : ℕ} (hp : 2 < p) (hP : p ≤ P) (hu : 0 < U) :
    let a := 1+1/(P:ℚ)
    let b := a-1/(p:ℚ)
    let x := 1+(if P ≤ U then 1/(P:ℚ) else 0)
    let y := x-(if p ≤ U then 1/(p:ℚ) else 0)
    let D := (if P ≤ U then P else 1)*(if p ≤ U then p else 1)
    (0 < b ∧ b < a ∧ 0 < y ∧ y ≤ x ∧ x ≤ a ∧ x-y ≤ a-b) ∧ a ≤ 2 ∧
      |a-x| ≤ 1/(U:ℚ) ∧ |b-y| ≤ 1/(U:ℚ) ∧
      (0 < D ∧ (∃ i : ℤ,x*D=i) ∧ (∃ j : ℤ,y*D=j)) ∧ (x=a → P ≤ U) := by
  intro a b x y D
  have h1 : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have h2 : (p:ℚ) ≤ P := by exact_mod_cast hP
  have h3 : 0 < (p:ℚ) := by linarith
  have h4 : 0 < (P:ℚ) := by linarith
  have hc : 1/(p:ℚ)<1 := (div_lt_one h3).mpr h1
  have hr : 0 < 1/(P:ℚ) := by positivity
  have hs : 1/(P:ℚ) ≤ 1/(p:ℚ) := one_div_le_one_div_of_le h3 h2
  have hq : 0 < 1/(U:ℚ) := by positivity
  by_cases hf : P ≤ U
  · have hi := hP.trans hf
    simp only [a,b,x,y,D,if_pos hf,if_pos hi]
    refine ⟨by constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith,le_rfl,le_rfl⟩],
      by linarith,by rw [sub_self,abs_zero];exact hq.le,by rw [sub_self,abs_zero];exact hq.le,
      ⟨Nat.mul_pos (by omega) (by omega),⟨((P:ℤ)+1)*p,?_⟩,⟨((P:ℤ)+1)*p-P,?_⟩⟩,fun _ => hf⟩ <;>
        push_cast <;> field_simp
  have huP : 1/(P:ℚ) ≤ 1/(U:ℚ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_of_not_ge hf)
  by_cases hi : p ≤ U
  · simp only [a,b,x,y,D,if_neg hf,if_pos hi,one_mul,add_zero]
    refine ⟨⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩,
      by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
      ⟨by omega,⟨p,by simp⟩,⟨(p:ℤ)-1,?_⟩⟩,by intro;linarith⟩
    push_cast;field_simp
  have hup : 1/(p:ℚ) ≤ 1/(U:ℚ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_of_not_ge hi)
  simp only [a,b,x,y,D,if_neg hf,if_neg hi,one_mul,add_zero,sub_zero]
  exact ⟨⟨by linarith,by linarith,by norm_num,le_rfl,by linarith,by linarith⟩,
    by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
    ⟨by norm_num,⟨1,by simp⟩,⟨1,by simp⟩⟩,by intro;linarith⟩

set_option maxHeartbeats 850000 in
private lemma height98 {s : Finset ℕ} {f : ℕ → ℕ} (hc : 2 ≤ s.card)
    (hp : ∀ p ∈ s, p.Prime ∧ 2 < p ∧ 2 ≤ f p)
    (he : (∏ p ∈ s,(1+p^f p))=(∏ p ∈ s,(1+Nat.totient (p^f p)))+∏ p ∈ s,p^f p) :
    (∏ p ∈ s,p^f p) ≤ (2*s.card*2^s.card+1)^(2^(s.card*2)) := by
  let w := fun i : ℕ × Bool => if i.2 then i.1^f i.1 else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ s ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hh := (hp i.1 (mem_product.mp hi).1).1.pos
    unfold w;split <;> positivity
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold w (2*s.card*2^s.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  let a := fun p : ℕ => 1+1/((p:ℚ)^f p)
  let b := fun p : ℕ => a p - 1/(p:ℚ)
  let x := fun p : ℕ => 1+(if p^f p ≤ U then 1/((p:ℚ)^f p) else 0)
  let y := fun p : ℕ => x p - (if p ≤ U then 1/(p:ℚ) else 0)
  let D := fun p => (if p^f p ≤ U then p^f p else 1)*(if p ≤ U then p else 1)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  have hl (p : ℕ) (hi : p ∈ s) :
      (0 < b p ∧ b p < a p ∧ 0 < y p ∧ y p ≤ x p ∧ x p ≤ a p ∧ x p-y p ≤ a p-b p) ∧
      a p ≤ 2 ∧ |a p-x p| ≤ 1/(U:ℚ) ∧ |b p-y p| ≤ 1/(U:ℚ) ∧
      (0 < D p ∧ (∃ i : ℤ,x p*D p=i) ∧ (∃ j : ℤ,y p*D p=j)) ∧ (x p=a p → p^f p ≤ U) := by
    obtain ⟨_,ht,hf⟩ := hp p hi
    simpa only [Nat.cast_pow] using drop98 ht (Nat.le_self_pow (show f p ≠ 0 by omega) p) hu
  have hx := perturb98 s a x hu (fun p hi => by
    obtain ⟨⟨_,_,h,hl,hr,_⟩,ht,hu,_⟩ := hl p hi
    exact ⟨h.le.trans (hl.trans hr),ht,h.le.trans hl,hr.trans ht,hu⟩)
  have hy := perturb98 s b y hu (fun p hi => by
    obtain ⟨⟨h,h',hy,hl,hr,_⟩,ht,_,hu,_⟩ := hl p hi
    exact ⟨h.le,h'.le.trans ht,hy.le,hl.trans (hr.trans ht),hu⟩)
  have hab : (∏ i ∈ s,a i)-(∏ i ∈ s,b i)=1 := products98 hp he
  have hxy := round98 s x y D hu (fun i hi => (hl i hi).2.2.2.2.1) hprod (by
    rw [show 2*s.card*(2:ℚ)^s.card/U = 2*(s.card*(2:ℚ)^s.card/U) by ring]
    apply abs_le.mpr
    have h₁ := abs_le.mp hx
    have h₂ := abs_le.mp hy
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hab])
  have hall := strict98 hc (fun i hi => (hl i hi).1) (hab.trans hxy.symm)
  apply le_trans _ hmax
  apply le_trans _ (show (2*s.card*2^s.card+1)*(∏ i ∈ s,D i) ≤ U from hprod)
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by positivity))
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i hi
  have hi' := (hl i hi).2.2.2.2.2 (hall i hi)
  unfold D
  rw [if_pos hi']
  exact Nat.le_mul_of_pos_right _ (by split;exact (hp i hi).1.pos;exact Nat.one_pos)

-- Product equation from @masmt555 (#125416) and Ligh & Wall (1987), Theorems 4 and 5.
-- For a prime congruent to -1 modulo 3, the two factors vanish at opposite parities.
set_option maxHeartbeats 850000 in
private lemma three98 {s : Finset ℕ} {f : ℕ → ℕ}
    (hp : ∀ p ∈ s, p.Prime ∧ 2 < p ∧ 2 ≤ f p)
    (he : (∏ p ∈ s, (1 + p ^ f p)) =
      (∏ p ∈ s, (1 + Nat.totient (p ^ f p))) + ∏ p ∈ s, p ^ f p) :
    let E := ∃ p ∈ s, p % 3 = 2 ∧ Even (f p)
    let O := ∃ p ∈ s, p % 3 = 2 ∧ Odd (f p)
    (3 ∈ s → (E ↔ O)) ∧ (3 ∉ s → ¬ (E ∧ O)) := by
  intro E O
  have hlocal (p) (h : p ∈ s) :
      ((↑(1 + p ^ f p : ℕ) : ZMod 3) = 0 ↔ p % 3 = 2 ∧ Odd (f p)) ∧
      ((↑(1 + Nat.totient (p ^ f p) : ℕ) : ZMod 3) = 0 ↔ p % 3 = 2 ∧ Even (f p)) := by
    obtain ⟨hprime, _, hexp⟩ := hp p h
    rw [Nat.totient_prime_pow hprime (by omega : 0 < f p)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hprime.one_lt.le,
      Nat.cast_one, Nat.cast_pow]
    have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hcast : (p : ZMod 3) = 0 := by rw [← ZMod.natCast_mod, h0, Nat.cast_zero]
      simp [hcast, h0, zero_pow (by omega : f p ≠ 0), zero_pow (by omega : f p - 1 ≠ 0)]
    · have hcast : (p : ZMod 3) = 1 := by rw [← ZMod.natCast_mod, h1, Nat.cast_one]
      simp [hcast, h1]
      decide
    · have hcast : (p : ZMod 3) = -1 := by rw [← ZMod.natCast_mod, h2]; decide
      rcases Nat.even_or_odd (f p) with hf | hf
      · have hf' : Odd (f p - 1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at hf; omega
        simp only [hcast, h2, hf.neg_one_pow, hf'.neg_one_pow, hf,
          Nat.not_odd_iff_even.mpr hf]
        decide
      · have hf' : Even (f p - 1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at hf; omega
        simp only [hcast, h2, hf.neg_one_pow, hf'.neg_one_pow, hf,
          Nat.not_even_iff_odd.mpr hf]
        decide
  let A : ZMod 3 := ↑(∏ p ∈ s, (1 + p ^ f p))
  let B : ZMod 3 := ↑(∏ p ∈ s, (1 + Nat.totient (p ^ f p)))
  let M : ZMod 3 := ↑(∏ p ∈ s, p ^ f p)
  have hA : A = 0 ↔ O := by
    dsimp only [A]
    rw [Nat.cast_prod, prod_eq_zero_iff]
    exact exists_congr fun p => and_congr_right fun h => (hlocal p h).1
  have hB : B = 0 ↔ E := by
    dsimp only [B]
    rw [Nat.cast_prod, prod_eq_zero_iff]
    exact exists_congr fun p => and_congr_right fun h => (hlocal p h).2
  have hM : M = 0 ↔ 3 ∈ s := by
    dsimp only [M]
    rw [Nat.cast_prod, prod_eq_zero_iff]
    simp only [ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨p, h, hd⟩
      rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p h).1).mp
        (Nat.prime_three.dvd_of_dvd_pow hd)]
      exact h
    · intro h
      exact ⟨3, h, dvd_pow_self 3 (by have := (hp 3 h).2.2; omega)⟩
  have heq : A = B + M := by dsimp only [A, B, M]; rw [he, Nat.cast_add]
  constructor
  · intro h
    rw [← hB, ← hA, heq, hM.mpr h, add_zero]
  · rintro h ⟨hE, hO⟩
    have hz := hA.mpr hO
    rw [heq, hB.mpr hE, zero_add] at hz
    exact h (hM.mp hz)

def H1 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ), 142 ≤ s.card →
    (∀ p ∈ s, p.Prime ∧ 2 < p ∧ 2 ≤ f p) →
    (∏ p ∈ s,p^f p) ≤ (2*s.card*2^s.card+1)^(2^(s.card*2)) →
    Odd (s.filter fun p => p%4=3 ∧ Even (f p)).card →
    (∃ q ∈ s, (∀ p ∈ s, p ≤ q) ∧ ¬ q ∣ ∏ p ∈ s.erase q,(1+Nat.totient (p^f p))) →
    let E := ∃ p ∈ s, p%3=2 ∧ Even (f p)
    let O := ∃ p ∈ s, p%3=2 ∧ Odd (f p)
    3 ∈ s → (E ↔ O) →
    (∏ p ∈ s,(1+p^f p)) ≠ (∏ p ∈ s,(1+Nat.totient (p^f p))) + ∏ p ∈ s,p^f p

def H2 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ), 142 ≤ s.card →
    (∀ p ∈ s, p.Prime ∧ 2 < p ∧ 2 ≤ f p) →
    (∏ p ∈ s,p^f p) ≤ (2*s.card*2^s.card+1)^(2^(s.card*2)) →
    Odd (s.filter fun p => p%4=3 ∧ Even (f p)).card →
    (∃ q ∈ s, (∀ p ∈ s, p ≤ q) ∧ ¬ q ∣ ∏ p ∈ s.erase q,(1+Nat.totient (p^f p))) →
    let E := ∃ p ∈ s, p%3=2 ∧ Even (f p)
    let O := ∃ p ∈ s, p%3=2 ∧ Odd (f p)
    3 ∉ s → ¬ (E ∧ O) →
    (∏ p ∈ s,(1+p^f p)) ≠ (∏ p ∈ s,(1+Nat.totient (p^f p))) + ∏ p ∈ s,p^f p


theorem main : H1 → H2 → OMA.R_oeis_a319800_R1.H1 := by
  intro h₁ h₂ S f hc hp m A B H hH hHm q hq hmax C hC hreg he
  have hn : q ∉ S := fun h => lt_irrefl q (hmax q h)
  let b := H.factorization q
  have hb : 1 ≤ b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hq' := Nat.prime_of_mem_primeFactors hq
  let s := insert q S
  let g := Function.update f q (b+1)
  have hcard : 142 ≤ s.card := by unfold s;rw [card_insert_of_notMem hn];omega
  have htwo : 2 ≤ s.card := by omega
  have hfull : ∀ p ∈ s, p.Prime ∧ 2 < p ∧ 2 ≤ g p := by
    intro p hi
    rcases mem_insert.mp hi with rfl|hi
    · obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < S.card)
      exact ⟨hq',(hp r hr).2.1.trans (hmax _ hr),by simp [g];omega⟩
    · rw [show g p = f p from Function.update_of_ne (ne_of_mem_of_not_mem hi hn) _ _]
      exact hp p hi
  have hr : ∃ r ∈ s, (∀ p ∈ s, p ≤ r) ∧ ¬ r ∣ ∏ p ∈ s.erase r,(1+Nat.totient (p^g p)) := by
    refine ⟨q,mem_insert_self ..,fun p hi => ?_,?_⟩
    · rcases mem_insert.mp hi with h|h
      · exact h.le
      · exact (hmax p h).le
    · rw [show s.erase q = S from erase_insert hn]
      have eq : (∏ p ∈ S,(1+Nat.totient (p^g p))) = B := by
        apply prod_congr rfl
        intro p hi
        rw [show g p = f p from Function.update_of_ne (ne_of_mem_of_not_mem hi hn) _ _]
      rwa [eq]
  have eq := lift98 (f := f) hq' hb hn hH hHm hC he
  have hbound := height98 htwo hfull eq
  have hodd := four98 htwo hfull eq
  have hthree := three98 hfull eq
  by_cases h : 3 ∈ s
  · exact h₁ s g hcard hfull hbound hodd hr h (hthree.1 h) eq
  · exact h₂ s g hcard hfull hbound hodd hr h (hthree.2 h) eq

end OMA.R_oeis_a319800_R1_H1_R1

