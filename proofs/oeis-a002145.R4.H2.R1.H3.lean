import OMAReductions.R_oeis_a002145_R4_H2_R1

/-!
Every e in (100000, 100000000] congruent to 10 modulo 12 is a sum of
primes in the classes 5 and 5, respectively. The first prime can be
chosen among 12*i+5 with 0 ≤ i < 256. For each possible first prime,
shift the sieve of composite second summands into alignment. A failure
of representation would set a bit in every shifted mask. The kernel
checks that each of the 32 intersections is empty on its interval.
-/
private def dots (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => let a := dots p d; a ||| (a <<< (p <<< d))

private lemma dots_hit (p d k : ℕ) (hk : k < 2^d) :
    (dots p d).testBit (p*k) = true := by
  induction d generalizing k with
  | zero => simp only [pow_zero] at hk; simp [dots, show k = 0 by omega]
  | succ d ih =>
    rw [dots, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : k < 2^d
    · exact Or.inl (ih k h)
    rw [pow_succ] at hk
    right
    rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Bool.and_eq_true, decide_eq_true_eq,
      ← Nat.mul_sub]
    exact ⟨Nat.mul_le_mul_left _ (by omega),ih _ (by omega)⟩

private def ones (w : ℕ) := (1 <<< w)-1

private lemma ones_hit {j w : ℕ} (h : j < w) : (ones w).testBit j = true := by
  simp [ones, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, h]



-- One bit per possible large summand, representing 12*(o+j)+b.
-- Since p^2 = 1 mod 12, the index b*floor(p^2/12) is a zero mod p.
-- Check the proposed offset directly. An invalid offset would rule out
-- using the entire window as a source of primes.
private def stripe (b o w p : ℕ) : ℕ :=
  let z := b * (p*p/12)
  let u := (z+p-o%p)%p
  if (12*(o+u)+b)%p = 0 then dots p ((w/p).log2+1) <<< u else ones w

private lemma stripe_hit {b o w p j : ℕ} (hp : 0 < p) (hc : p.Coprime 12) (hj : j < w)
    (hd : p ∣ 12*(o+j)+b) : (stripe b o w p).testBit j = true := by
  let u := (b*(p*p/12)+p-o%p)%p
  change (if (12*(o+u)+b)%p = 0 then dots p ((w/p).log2+1) <<< u else ones w).testBit j = true
  split
  · rename_i hu
    have hv : 12*(o+j)+b ≡ 12*(o+u)+b [MOD p] := (Nat.dvd_iff_mod_eq_zero.mp hd).trans hu.symm
    have he : j ≡ u [MOD p] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl o)
      (Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel (Nat.ModEq.refl b) hv))
    have hjp : j%p = u := he.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ hp))
    have hsum := Nat.mod_add_div j p
    rw [hjp] at hsum
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      show j-u = p*(j/p) by omega]
    exact ⟨by omega, dots_hit _ _ _ ((Nat.div_le_div_right hj.le).trans_lt Nat.lt_log2_self)⟩
  · exact ones_hit hj

-- A balanced tree of odd divisors. Skip composite leaves above 100 by
-- testing coprimality with 100!, which retains every prime there.
private def cross (b o w : ℕ) : ℕ → ℕ → ℕ
  | 0, i =>
    let p := 2*i+1
    if p = 1 ∨ p.gcd 12 ≠ 1 then 0 else
    if p ≤ 100 ∨ p.gcd (Nat.factorial 100) = 1 then stripe b o w p else 0
  | d+1, i =>
    if 10000 < 2*i+1 then 0 else
    cross b o w d i ||| cross b o w d (i+(1 <<< d))

private lemma cross_hit {b o w p j : ℕ} (hp : p.Prime) (ht : p ≤ 10000)
    (hc : p.Coprime 12) (hj : j < w) (hd : p ∣ 12*(o+j)+b)
    (d i : ℕ) (hl : i ≤ p/2) (hu : p/2 < i+2^d) : (cross b o w d i).testBit j = true := by
  have hn := hp.coprime_iff_not_dvd.mp hc
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by intro e; rw [e] at hn; exact hn (by decide)))
  induction d generalizing i with
  | zero =>
    simp only [pow_zero] at hu
    have he : 2*i+1 = p := by omega
    have hs : p ≤ 100 ∨ p.gcd (Nat.factorial 100) = 1 := by
      by_cases h : p ≤ 100
      · exact .inl h
      · exact .inr (hp.coprime_iff_not_dvd.mpr (by rwa [hp.dvd_factorial])).gcd_eq_one
    have hbad : ¬(p = 1 ∨ p.gcd 12 ≠ 1) := not_or.mpr ⟨hp.ne_one,not_not.mpr hc.gcd_eq_one⟩
    rw [cross,he,if_neg hbad,if_pos hs]
    exact stripe_hit hp.pos hc hj hd
  | succ d ih =>
    rw [pow_succ] at hu
    rw [cross,if_neg (by omega),Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul]
    by_cases h : p/2 < i+2^d
    · exact .inl (ih _ hl h)
    · exact .inr (ih _ (by omega) (by omega))

private lemma composite_hit {b o w j : ℕ} (hb : b.Coprime 12) (hj : j < w)
    (hl : 2 ≤ 12*(o+j)+b) (hu : 12*(o+j)+b ≤ 100000000) (hn : ¬(12*(o+j)+b).Prime) :
    (cross b o w 13 0).testBit j = true := by
  let x := 12*(o+j)+b
  have hp := Nat.minFac_prime (show x ≠ 1 by unfold x; omega)
  have hd := Nat.minFac_dvd x
  have hs := Nat.minFac_sq_le_self (show 0 < x by unfold x; omega) hn
  have ht : x.minFac ≤ 10000 := by
    by_contra! h
    have hi := Nat.pow_le_pow_left (show 10001 ≤ x.minFac by omega) 2
    change x ≤ 100000000 at hu
    omega
  have hc : x.Coprime 12 := by
    unfold x
    rw [add_comm,Nat.coprime_add_mul_left_left]
    exact hb
  exact cross_hit hp ht (hc.of_dvd_left hd) hj hd 13 0 (Nat.zero_le _) (by omega)


private lemma small_prime {r : ℕ} (hl : 2 ≤ r) (hu : r ≤ 3600)
    (hc : r.gcd (Nat.factorial 60) = 1) : r.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (show r ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (show 0 < r by omega) hn
  have ht : r.minFac ≤ 60 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 61 ≤ r.minFac by omega) 2
    omega
  have hv : r.minFac.Coprime (Nat.factorial 60) := Nat.Coprime.of_dvd_left (Nat.minFac_dvd r) hc
  exact hp.coprime_iff_not_dvd.mp hv (hp.dvd_factorial.mpr ht)

-- Intersect the obstruction masks for all eligible small summands.
private def avoid (a w M : ℕ) : ℕ → ℕ → ℕ
  | 0, i =>
    let r := 12*i+a
    if 2 ≤ r ∧ r.gcd (Nat.factorial 60) = 1 then M >>> (256-i) else ones w
  | d+1, i => avoid a w M d i &&& avoid a w M d (i+(1 <<< d))

private def Pair (a b e : ℕ) : Prop :=
  ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r % 12 = a ∧ s % 12 = b ∧ e = r+s

private lemma missed {a b o w j : ℕ} (ha : a < 12) (hb : b < 12) (hc : b.Coprime 12)
    (ho : 257 ≤ o) (hj : j < w) (ht : 12*(o+j)+a+b ≤ 100000000)
    (hn : ¬Pair a b (12*(o+j)+a+b)) (d i : ℕ) (hr : i+2^d ≤ 256) :
    (avoid a w (cross b (o-256) (w+256) 13 0) d i).testBit j = true := by
  induction d generalizing i with
  | zero =>
    simp only [pow_zero] at hr
    rw [avoid]
    split
    · rename_i h
      have hp := small_prime h.1 (by omega) h.2
      rw [Nat.testBit_shiftRight]
      apply composite_hit hc (by omega) (by omega) (by omega)
      intro hs
      exact hn ⟨12*i+a,_,hp,hs,by omega,by omega,by omega⟩
    · exact ones_hit hj
  | succ d ih =>
    rw [pow_succ] at hr
    rw [avoid,Nat.testBit_and,Bool.and_eq_true,Nat.shiftLeft_eq,one_mul]
    exact ⟨ih _ (by omega),ih _ (by omega)⟩

private def Covered (a b lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → 12*i+a+b ≤ 100000000 → Pair a b (12*i+a+b)

private def unresolved (a b o w : ℕ) :=
  ones w &&& avoid a w (cross b (o-256) (w+256) 13 0) 8 0

private theorem checked {a b lo hi : ℕ} (ha : a < 12) (hb : b < 12) (hc : b.Coprime 12)
    (ho : 257 ≤ lo) (h : unresolved a b lo (hi-lo) = 0) : Covered a b lo hi := by
  intro i hl hu ht
  by_contra hn
  have hj : i-lo < hi-lo := by omega
  have hit := missed ha hb hc ho hj (by rwa [Nat.add_sub_of_le hl])
    (by rwa [Nat.add_sub_of_le hl]) 8 0 (by decide)
  have he : (unresolved a b lo (hi-lo)).testBit (i-lo) = false := by rw [h]; simp
  rw [unresolved,Nat.testBit_and,ones_hit hj,hit] at he
  contradiction

private theorem adjacent {a b l m r : ℕ} (h : Covered a b l m) (g : Covered a b m r) :
    Covered a b l r := by
  intro i hl hu ht
  exact (lt_or_ge i m).elim (fun t => h i hl t ht) (fun t => g i t hu ht)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem all_windows : Covered 5 5 8333 8333333 := by
  have w0 : Covered 5 5 8333 268490 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w1 : Covered 5 5 268490 528647 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w2 : Covered 5 5 528647 788804 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w3 : Covered 5 5 788804 1048961 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w4 : Covered 5 5 1048961 1309118 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w5 : Covered 5 5 1309118 1569275 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w6 : Covered 5 5 1569275 1829432 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w7 : Covered 5 5 1829432 2089589 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w8 : Covered 5 5 2089589 2349746 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w9 : Covered 5 5 2349746 2609903 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w10 : Covered 5 5 2609903 2870060 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w11 : Covered 5 5 2870060 3130217 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w12 : Covered 5 5 3130217 3390374 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w13 : Covered 5 5 3390374 3650531 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w14 : Covered 5 5 3650531 3910688 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w15 : Covered 5 5 3910688 4170845 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w16 : Covered 5 5 4170845 4431002 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w17 : Covered 5 5 4431002 4691159 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w18 : Covered 5 5 4691159 4951316 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w19 : Covered 5 5 4951316 5211473 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w20 : Covered 5 5 5211473 5471630 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w21 : Covered 5 5 5471630 5731787 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w22 : Covered 5 5 5731787 5991944 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w23 : Covered 5 5 5991944 6252101 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w24 : Covered 5 5 6252101 6512258 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w25 : Covered 5 5 6512258 6772415 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w26 : Covered 5 5 6772415 7032572 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w27 : Covered 5 5 7032572 7292729 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w28 : Covered 5 5 7292729 7552886 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w29 : Covered 5 5 7552886 7813043 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w30 : Covered 5 5 7813043 8073200 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have w31 : Covered 5 5 8073200 8333333 :=
    checked (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact (adjacent (adjacent (adjacent (adjacent (adjacent w0 w1) (adjacent w2 w3)) (adjacent (adjacent w4 w5) (adjacent w6 w7))) (adjacent (adjacent (adjacent w8 w9) (adjacent w10 w11)) (adjacent (adjacent w12 w13) (adjacent w14 w15)))) (adjacent (adjacent (adjacent (adjacent w16 w17) (adjacent w18 w19)) (adjacent (adjacent w20 w21) (adjacent w22 w23))) (adjacent (adjacent (adjacent w24 w25) (adjacent w26 w27)) (adjacent (adjacent w28 w29) (adjacent w30 w31)))))

theorem OMA.solution : OMA.R_oeis_a002145_R4_H2_R1.H3 := by
  intro e hlo hhi hm
  have he : 12*(e/12)+5+5 = e := by omega
  have h := all_windows (e/12) (by omega) (by omega) (by omega)
  rw [he] at h
  exact h
