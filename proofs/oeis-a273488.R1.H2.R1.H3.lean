import OMAReductions.R_oeis_a273488_R1_H2_R1

-- Credit: @para1lel. The residue and interval requirements come from
-- @AlbertYe2's reduction of Sun's conjecture for A273488.

namespace OMA.CubeWindow
open Finset

private def valid (S : Finset ℕ) : Prop := ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p
private abbrev free (S : Finset ℕ) (d : ℕ) : Prop := ∀ p ∈ S, ¬p ∣ d

private def survivors (S : Finset ℕ) (b d L : ℕ) : Finset ℕ :=
  (range L).filter fun i => free S (b+d*i)

private theorem residue {p : ℕ} (hp : p.Prime) (b d : ℕ) (hd : ¬ p ∣ d) :
    ∃ r < p, ∀ i : ℕ, p ∣ b+d*i ↔ i%p=r := by
  have : Fact p.Prime := ⟨hp⟩
  let r : ZMod p := -(b : ZMod p)/d
  have h : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d p).mp hd
  refine ⟨r.val, ZMod.val_lt r, fun i => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ← ZMod.val_natCast]
  have hr : (d : ZMod p)*r = -b := mul_div_cancel₀ _ h
  have heq : (i : ZMod p).val=r.val ↔ (i : ZMod p)=r := by
    refine ⟨fun e => ?_, fun e => congrArg ZMod.val e⟩
    simpa using congrArg (fun k : ℕ => (k : ZMod p)) e
  rw [heq, add_eq_zero_iff_neg_eq, ← hr, mul_right_inj' h, eq_comm]

-- Erasing one prime from the sieve leaves exactly one exceptional
-- progression. Its length differs from L/p by less than one.
private theorem split {p b d L : ℕ} {S : Finset ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) :
    ∃ r K : ℕ, p*K < L+p ∧ L < p*K+p ∧
      (survivors (insert p S) b d L).card +
        (survivors S (b+d*r) (d*p) K).card = (survivors S b d L).card := by
  obtain ⟨r,hr,hm⟩ := residue hp b d hd
  let K := (L+p-1-r)/p
  have h1 : p*K+r < L+p := by
    have h := Nat.div_mul_le_self (L+p-1-r) p
    rw [mul_comm] at h
    unfold K
    omega
  have h2 : L ≤ p*K+r := by
    have h := Nat.lt_div_mul_add (a:=L+p-1-r) hp.pos
    rw [mul_comm] at h
    unfold K
    omega
  refine ⟨r,K,by omega,by omega,?_⟩
  have hk (j : ℕ) : j < K ↔ r+p*j < L := by
    constructor
    · intro hj
      have h := Nat.mul_le_mul_left p hj
      rw [Nat.mul_succ] at h
      omega
    · intro hj
      by_contra! hc
      have := Nat.mul_le_mul_left p hc
      omega
  have hw : survivors (insert p S) b d L =
      (survivors S b d L).filter (fun i => ¬p ∣ b+d*i) := by
    ext i
    simp [survivors,free,and_left_comm,and_comm]
  have he (j : ℕ) : b+d*(r+p*j) = b+d*r+d*p*j := by ring
  have hx : (survivors S (b+d*r) (d*p) K).card =
      ((survivors S b d L).filter (fun i => p ∣ b+d*i)).card := by
    apply card_bij (fun j _ => r+p*j)
    · intro j hj
      simp only [survivors,mem_filter,mem_range] at hj ⊢
      exact ⟨⟨(hk j).mp hj.1, (he j).symm ▸ hj.2⟩,
        (hm _).mpr (by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr])⟩
    · intro j _ k _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel h)
    · intro i hi
      simp only [survivors,mem_filter,mem_range] at hi
      have e := Nat.mod_add_div i p
      rw [(hm _).mp hi.2] at e
      refine ⟨i/p,?_,e⟩
      simp only [survivors,mem_filter,mem_range, hk, ← he, e]
      exact hi.1
  rw [hw,hx,add_comm]
  exact card_filter_add_card_filter_not _

private def density (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1-1/(p : ℚ))

private theorem density_bounds {S : Finset ℕ} (hv : valid S) :
    (4/5 : ℚ)^S.card ≤ density S ∧ density S ≤ 1 := by
  have hb (p : ℕ) (hp : p ∈ S) : (4/5 : ℚ) ≤ 1-1/(p : ℚ) := by
    have h : (5:ℚ) ≤ p := by exact_mod_cast (hv p hp).2
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 5) h
    linarith
  constructor
  · rw [← prod_const]
    exact prod_le_prod (fun _ _ => by norm_num) hb
  · apply prod_le_one
    · exact fun p hp => le_trans (by norm_num) (hb p hp)
    · intro p _
      exact sub_le_self _ (by positivity)

private theorem discrepancy {S : Finset ℕ} (hv : valid S) (b d L : ℕ) (hd : free S d) :
    |((survivors S b d L).card : ℚ) - L*density S| ≤ 2^S.card - 1 := by
  induction S using Finset.induction_on generalizing b d L with
  | empty => simp [survivors,free,density]
  | @insert p S hps ih =>
    obtain ⟨hp,h5⟩ := hv p (mem_insert_self _ _)
    have hv' : valid S := fun q h => hv q (mem_insert_of_mem h)
    have hd' : free S d := fun q h => hd q (mem_insert_of_mem h)
    have hdp : free S (d*p) := by
      intro q h hdiv
      obtain ⟨hq,h5q⟩ := hv' q h
      have hqp := (hq.dvd_mul.mp hdiv).resolve_left (hd' q h)
      rcases (Nat.dvd_prime hp).mp hqp with he | he
      · omega
      · exact hps (he ▸ h)
    obtain ⟨r,K,hk1,hk2,hcard⟩ := split (b:=b) (L:=L) (S:=S) hp (hd p (mem_insert_self _ _))
    have h1 := ih hv' b d L hd'
    have h2 := ih hv' (b+d*r) (d*p) K hdp
    have hpq : (0:ℚ) < p := by exact_mod_cast hp.pos
    have herr : |(K:ℚ) - L/(p:ℚ)| ≤ 1 := by
      have hu : (p:ℚ)*K < L+(p:ℚ) := by exact_mod_cast hk1
      have hl : (L:ℚ) < p*K+(p:ℚ) := by exact_mod_cast hk2
      rw [abs_le]
      constructor
      · rw [le_sub_comm, div_le_iff₀ hpq]; linarith
      · rw [sub_le_comm, le_div_iff₀ hpq]; linarith
    obtain ⟨hlo,hhi⟩ := density_bounds hv'
    have h3 : |((K:ℚ) - L/(p:ℚ))*density S| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ density S by exact le_trans (by positivity) hlo)]
      exact mul_le_one₀ herr (le_trans (by positivity) hlo) hhi
    have hc : ((survivors (insert p S) b d L).card:ℚ) +
        (survivors S (b+d*r) (d*p) K).card = (survivors S b d L).card := by
      exact_mod_cast hcard
    have he : density (insert p S) = (1-1/(p:ℚ))*density S := prod_insert hps
    rw [he,card_insert_of_notMem hps,pow_succ,abs_le]
    rw [abs_le] at h1 h2 h3
    simp only [div_eq_mul_inv, one_mul] at h3 ⊢
    constructor <;> linarith only [h1,h2,h3,hc]

-- The ith smallest sieving prime is at least q i. Capping the
-- list after 67 is sufficient for the geometric tail.
private def q (i : ℕ) : ℕ :=
  [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67].getD (min i 16) 67

private def prim (k : ℕ) := ∏ i ∈ range k, q i
private def loss (L k : ℕ) := ∑ i ∈ range k, ((L-1)/q i+1)

private theorem qBound (i : ℕ) : 0 < q i ∧
    ((range (q i)).filter fun p => p.Prime ∧ 5 ≤ p).card ≤ i := by
  have tab : ∀ j : Fin 17, 0 < q j ∧
      ((range (q j)).filter fun p => p.Prime ∧ 5 ≤ p).card ≤ j.val := by
    decide +kernel
  obtain ⟨h,h'⟩ := tab ⟨min i 16,by omega⟩
  have he : q (min i 16) = q i := by simp [q]
  rw [he] at h h'
  exact ⟨h, h'.trans (min_le_left _ _)⟩

private theorem largestInd {P : Finset ℕ → Prop} (base : P ∅)
    (step : ∀ S : Finset ℕ, ∀ p : ℕ, p ∉ S → p.Prime → q S.card ≤ p → P S → P (insert p S))
    {S : Finset ℕ} (hv : valid S) : P S := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  rcases S.eq_empty_or_nonempty with h | h
  · exact h.symm ▸ base
  let p := S.max' h
  have hp : p ∈ S := max'_mem _ _
  have hlt : q (S.erase p).card ≤ p := by
    by_contra! bad
    have hs : S ⊆ (range (q (S.erase p).card)).filter (fun a => a.Prime ∧ 5 ≤ a) := by
      intro a ha
      exact mem_filter.mpr ⟨mem_range.mpr ((le_max' _ _ ha).trans_lt bad), hv a ha⟩
    exact (card_lt_card (erase_ssubset hp)).not_ge
      ((card_le_card hs).trans (qBound _).2)
  have smaller := ih _ (erase_ssubset hp) (fun a ha => hv a (mem_of_mem_erase ha))
  have bigger := step (S.erase p) p (notMem_erase _ _) (hv p hp).1 hlt smaller
  rwa [insert_erase hp] at bigger

private theorem prim_le {S : Finset ℕ} (hv : valid S) : prim S.card ≤ ∏ p ∈ S, p := by
  apply largestInd (P:=fun T => prim T.card ≤ ∏ p ∈ T, p) _ _ hv
  · simp [prim]
  intro T p hp _ hq ih
  rw [card_insert_of_notMem hp,prod_insert hp,prim,prod_range_succ,mul_comm]
  exact Nat.mul_le_mul hq ih

private theorem union_bound {S : Finset ℕ} (hv : valid S) (b d L : ℕ) (hd : free S d) :
    L ≤ (survivors S b d L).card + loss L S.card := by
  revert hd
  apply largestInd (P:=fun T => free T d → L ≤ (survivors T b d L).card + loss L T.card) _ _ hv
  · simp [survivors,free,loss]
  intro T p hp hp' hq ih hf
  have hf' : free T d := fun a ha => hf a (mem_insert_of_mem ha)
  obtain ⟨r,K,hk,_,hc⟩ := split (b:=b) (L:=L) (S:=T) hp' (hf p (mem_insert_self _ _))
  have hu : K ≤ (L-1)/q T.card+1 := by
    have hk' : K-1 ≤ (L-1)/p := by
      rw [Nat.le_div_iff_mul_le hp'.pos, Nat.sub_mul,mul_comm K,one_mul]
      omega
    have := hk'.trans (Nat.div_le_div_left hq (qBound _).1)
    omega
  have hc' : (survivors T (b+d*r) (d*p) K).card ≤ K := by
    exact (card_filter_le _ _).trans_eq (card_range K)
  have := ih hf'
  rw [card_insert_of_notMem hp,loss,sum_range_succ]
  unfold loss at this
  omega

-- A length for which the sieve leaves at least one position.
private def width (k : ℕ) :=
  if k < 17 then [1,2,3,4,5,7,9,21,60].getD k 160
  else 6000000*3^(k-17)

private theorem small_table : ∀ k : Fin 17,
    loss (width k) k < width k ∧
      (2160 * width k ^ 3 ≤ prim k ∨
        (width k ≤ 7 ∧ 2160 * width k ^ 3 ≤ 10000 * prim k)) := by
  decide +kernel

private theorem large_table {k : ℕ} (h : 17 ≤ k) :
    2160 * width k ^ 3 ≤ prim k ∧ (2:ℚ)^k ≤ width k * (4/5:ℚ)^k := by
  induction k, h using Nat.le_induction with
  | base =>
    constructor
    · decide +kernel
    · norm_num [width]
  | succ k hk ih =>
    have hw : width (k+1) = 3*width k := by
      rw [width,width,if_neg (by omega),if_neg (by omega),
        show k+1-17=k-17+1 by omega,pow_succ]
      ring
    have hq : q k=67 := by simp [q,min_eq_right (show 16 ≤ k by omega)]
    constructor
    · rw [hw,prim,prod_range_succ,hq]
      calc
        _ = 2160 * width k ^ 3 * 27 := by ring
        _ ≤ _ := Nat.mul_le_mul ih.1 (by decide)
    · rw [hw,pow_succ,pow_succ (4/5:ℚ),Nat.cast_mul,Nat.cast_ofNat]
      linarith only [ih.2, show 0 ≤ (2:ℚ)^k by positivity]

private theorem width_bound (k : ℕ) :
    2160 * width k ^ 3 ≤ prim k ∨
      (width k ≤ 7 ∧ 2160 * width k ^ 3 ≤ 10000 * prim k) := by
  by_cases hk : k < 17
  · exact (small_table ⟨k,hk⟩).2
  · exact Or.inl (large_table (le_of_not_gt hk)).1

private theorem sieve {S : Finset ℕ} (hv : valid S) (b d : ℕ) (hd : free S d) :
    ∃ i < width S.card, free S (b+d*i) := by
  let L := width S.card
  have h : 0 < (survivors S b d L).card := by
    by_cases hk : S.card < 17
    · have hu : loss L S.card < L := (small_table ⟨S.card,hk⟩).1
      have := union_bound hv b d L hd
      omega
    have h1 : (2:ℚ)^S.card ≤ L * density S :=
      (large_table (le_of_not_gt hk)).2.trans
        (mul_le_mul_of_nonneg_left (density_bounds hv).1 (Nat.cast_nonneg L))
    have h2 := (abs_le.mp (discrepancy hv b d L hd)).1
    have h3 : (0:ℚ) < (survivors S b d L).card := by linarith
    exact_mod_cast h3
  simpa only [card_pos,survivors,Finset.Nonempty, mem_filter,mem_range] using h

-- Start immediately after the last member of the residue class below
-- the lower endpoint. The number of permitted steps is width S.card.
private theorem cross {S : Finset ℕ} {a d c N : ℕ} (hv : valid S) (hd : free S d)
    (ha : a < d) (hc : 0 < c) (hsmall : c*a^3 < N) :
    ∃ x t : ℕ, c*x^3 < N ∧ N ≤ c*t^3 ∧ t ≤ x + d*width S.card ∧
      t%d=a ∧ free S t := by
  have ex : ∃ j : ℕ, N ≤ c*(a+d*j)^3 := by
    refine ⟨N,?_⟩
    have he := Nat.mul_le_mul_right N (show 1 ≤ d by omega)
    have h1 : N ≤ a+d*N := by omega
    exact h1.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ hc))
  have hi := Nat.find_spec ex
  have hj : 0 < Nat.find ex := by
    by_contra! he
    rw [show Nat.find ex = 0 by omega, mul_zero, add_zero] at hi
    omega
  let x := a+d*(Nat.find ex-1)
  have hx : c*x^3 < N := lt_of_not_ge (Nat.find_min ex (by omega))
  have he : a+d*Nat.find ex=x+d := by
    unfold x
    rw [add_assoc, ← Nat.mul_succ, show (Nat.find ex-1).succ = Nat.find ex by omega]
  rw [he] at hi
  obtain ⟨i,his,hf⟩ := sieve hv (x+d) d hd
  refine ⟨x,x+d+d*i,hx,hi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),?_,?_,hf⟩
  · have hw := Nat.mul_le_mul_left d his
    rw [Nat.mul_succ] at hw
    omega
  · rw [Nat.add_mul_mod_self_left, ← he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem upper_wide {x w t n : ℕ} (hx : x^3 < n) (hw : 60*w^3 ≤ n)
    (ht : t ≤ x+w) : t^3 < 2*n := by
  have hn : 0 < n := by omega
  by_cases h : 10*x ≤ 39*w
  · have hm := Nat.pow_le_pow_left (show 10*t ≤ 49*w by omega) 3
    linarith only [hm,hw,hn]
  · have hm := Nat.pow_le_pow_left (show 39*t ≤ 49*x by omega) 3
    linarith only [hm,hx,hn]

private theorem upper_narrow {x w t n : ℕ} (hx : 4*x^3 < 5*n) (hw : 480*w^3 ≤ n)
    (ht : t ≤ x+w) : 4*t^3 < 7*n := by
  have hn : 0 < n := by omega
  by_cases h : 7*x ≤ 59*w
  · have hm := Nat.pow_le_pow_left (show 7*t ≤ 66*w by omega) 3
    linarith only [hm,hw,hn]
  · have hm := Nat.pow_le_pow_left (show 59*t ≤ 66*x by omega) 3
    linarith only [hm,hx,hn]

private theorem width_scale (d w : ℕ) (hd : d ≤ 6) :
    60*(d*w)^3 ≤ d*(2160*w^3) := by
  calc
    _ = d^2*(60*d*w^3) := by ring
    _ ≤ 6^2*(60*d*w^3) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd 2)
    _ = _ := by ring

private theorem fit_wide {n d k : ℕ} (hd : d ≤ 6) (hsize : d*prim k ≤ n)
    (h : 168^3 ≤ n ∨ d*(10000*prim k) ≤ n) : 60*(d*width k)^3 ≤ n := by
  rcases width_bound k with h1 | ⟨h1,h2⟩
  · exact (width_scale d _ hd).trans ((Nat.mul_le_mul_left d h1).trans hsize)
  rcases h with h|h
  · have hq := Nat.pow_le_pow_left (show d*width k ≤ 6*7 from Nat.mul_le_mul hd h1) 3
    omega
  · exact (width_scale d _ hd).trans ((Nat.mul_le_mul_left d h2).trans h)

private theorem fit_narrow {n d k : ℕ} (hd : d ≤ 6) (hsize : 8*d*prim k ≤ n)
    (h : 432^3 ≤ n) : 480*(d*width k)^3 ≤ n := by
  rcases width_bound k with h1 | ⟨h1,_⟩
  · have hw := Nat.mul_le_mul_left 8 ((width_scale d _ hd).trans (Nat.mul_le_mul_left d h1))
    rw [← mul_assoc,← mul_assoc 8 d] at hw
    exact hw.trans hsize
  · have hq := Nat.pow_le_pow_left (show d*width k ≤ 6*7 from Nat.mul_le_mul hd h1) 3
    omega

private theorem avoid {p d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hd : d=1 ∨ d=2 ∨ d=3 ∨ d=6) : ¬p ∣ d := by
  have h : d ∣ 2*3 := by rcases hd with rfl|rfl|rfl|rfl <;> decide
  intro hpd
  rcases hp.dvd_mul.mp (dvd_trans hpd h) with h2|h3
  · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega

private theorem times_eight {d n : ℕ} (hd : d=1 ∨ d=2 ∨ d=3 ∨ d=6)
    (hn : d ∣ n) (hs : 16 ∣ n) : 8*d ∣ n := by
  rcases hd with rfl|rfl|rfl|rfl
  · exact dvd_trans (by decide : 8*1 ∣ 16) hs
  · exact hs
  · exact (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd
      (dvd_trans (by decide : 8 ∣ 16) hs) hn
  · have h3 := dvd_trans (by decide : 3 ∣ 6) hn
    exact (by decide : Nat.Coprime 16 3).mul_dvd_of_dvd_of_dvd hs h3

private theorem size_div {n d : ℕ} {S : Finset ℕ} (hv : valid S) (hd : free S d)
    (hS : S ⊆ n.primeFactors) (hn : d ∣ n) : d*(∏ p ∈ S,p) ∣ n := by
  have hc : Nat.Coprime d (∏ p ∈ S,p) := Nat.Coprime.prod_right fun p hp =>
    ((hv p hp).1.coprime_iff_not_dvd.mpr (hd p hp)).symm
  have hs := prod_dvd_prod_of_subset S n.primeFactors (fun p => p) hS
  exact hc.mul_dvd_of_dvd_of_dvd hn (dvd_trans hs (Nat.prod_primeFactors_dvd n))

-- For small n all candidate t are below 256. Deleting the larger
-- sieving primes frees the full analytic factor for the length estimate.
private def factors (n : ℕ) :=
  n.primeFactors.filter fun p => 5 ≤ p ∧ (168^3 ≤ n ∨ p < 256)

private theorem factors_valid (n : ℕ) : valid (factors n) := by
  intro p hp
  obtain ⟨h,h5,_⟩ := mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors h,h5⟩

private theorem factor_bound {n k d : ℕ} (hn : 0 < n) (hs : n < 168^3)
    (hd : d=1 ∨ d=2 ∨ d=3 ∨ d=6) (hdn : d ∣ n) (hk : 10000 ≤ k) (hkn : k ∣ n)
    (hq : ∀ p : ℕ, p.Prime → p ∣ k → 256 ≤ p) :
    d*(10000*prim (factors n).card) ≤ n := by
  have hv := factors_valid n
  have hf : free (factors n) d := fun p hp => avoid (hv p hp).1 (hv p hp).2 hd
  have hc : Nat.Coprime (d*(∏ p ∈ factors n,p)) k := by
    apply Nat.Coprime.mul_left
    · exact (Nat.coprime_of_dvd fun p hp h => avoid hp (by have := hq p hp h; omega) hd).symm
    · refine Nat.Coprime.prod_left ?_
      intro p hp
      apply (hv p hp).1.coprime_iff_not_dvd.mpr
      intro h
      have := hq p (hv p hp).1 h
      have hl := (mem_filter.mp hp).2.2
      omega
  have hdiv := size_div hv hf (filter_subset _ _) hdn
  have hsize := Nat.le_of_dvd hn (hc.mul_dvd_of_dvd_of_dvd hdiv hkn)
  calc
    _ = d*prim (factors n).card*10000 := by ring
    _ ≤ _ := (Nat.mul_le_mul (Nat.mul_le_mul_left d (prim_le hv)) hk).trans hsize

private theorem analytic_product {s : Finset ℕ} {k : ℕ} (h : ∏ p ∈ s,p=k)
    (hp : ∀ p ∈ s, Nat.Prime p) (hl : 2 ≤ s.card) (hb : ∀ p ∈ s, 256 ≤ p) :
    10000 ≤ k ∧ ∀ p : ℕ, p.Prime → p ∣ k → 256 ≤ p := by
  have hk : 10000 ≤ k := by
    calc
      _ ≤ 256^2 := by decide
      _ ≤ 256^s.card := Nat.pow_le_pow_right (by decide) hl
      _ = ∏ _p ∈ s, (256:ℕ) := (prod_const _).symm
      _ ≤ ∏ p ∈ s,p := prod_le_prod (fun _ _ => Nat.zero_le _) hb
      _ = k := h
  refine ⟨hk,fun p hpr hpk => hb p ?_⟩
  rw [← Nat.primeFactors_prod hp,h]
  exact Nat.mem_primeFactors.mpr ⟨hpr,hpk,by omega⟩

private theorem window {n d a : ℕ} (hn : 10000 ≤ n)
    (hh : 168^3 ≤ n ∨ d*(10000*prim (factors n).card) ≤ n)
    (hd : d=1 ∨ d=2 ∨ d=3 ∨ d=6) (hdn : d ∣ n) (ha : a < d) :
    ∃ t : ℕ, n ≤ t^3 ∧ t^3 < 2*n ∧ t%d=a ∧ free (factors n) t ∧
      (432^3 ≤ n → 16 ∣ n → 5*n ≤ 4*t^3 ∧ 4*t^3 < 7*n) := by
  have hv := factors_valid n
  have hf : free (factors n) d := fun p hp => avoid (hv p hp).1 (hv p hp).2 hd
  have hsub : factors n ⊆ n.primeFactors := filter_subset _ _
  have h6 : d ≤ 6 := by omega
  have ha3 := Nat.pow_le_pow_left (show a ≤ 5 by omega) 3
  by_cases hnarr : 432^3 ≤ n ∧ 16 ∣ n
  · have hf' : free (factors n) (8*d) := by
      intro p hp hu
      have hpr := (hv p hp).1
      have h8 := (hpr.dvd_mul.mp hu).resolve_right (hf p hp)
      exact avoid hpr (hv p hp).2 (d:=2) (by simp)
        (hpr.dvd_of_dvd_pow (show p ∣ 2^3 from h8))
    have hdiv := size_div hv hf' hsub (times_eight hd hdn hnarr.2)
    have hsize := (Nat.mul_le_mul_left (8*d) (prim_le hv)).trans
      (Nat.le_of_dvd (show 0 < n by omega) hdiv)
    have hw := fit_narrow h6 hsize hnarr.1
    obtain ⟨x,t,hx,ht,he,hm,hft⟩ := cross (c:=4) (N:=5*n) hv hf ha (by decide) (by omega)
    have hu := upper_narrow hx hw he
    exact ⟨t,by omega,by omega,hm,hft,fun _ _ => ⟨ht,hu⟩⟩
  · have hdiv := size_div hv hf hsub hdn
    have hsize := (Nat.mul_le_mul_left d (prim_le hv)).trans
      (Nat.le_of_dvd (show 0 < n by omega) hdiv)
    have hw := fit_wide h6 hsize hh
    obtain ⟨x,t,hx,ht,he,hm,hft⟩ := cross (c:=1) (N:=n) hv hf ha (by decide) (by omega)
    rw [one_mul] at hx ht
    exact ⟨t,ht,upper_wide hx hw he,hm,hft,fun h1 h2 => (hnarr ⟨h1,h2⟩).elim⟩

end OMA.CubeWindow

open OMA.CubeWindow in
theorem OMA.solution : OMA.R_oeis_a273488_R1_H2_R1.H3 := by
  intro n hn h d a hd hdn ha
  have hsize : 10000 ≤ n ∧ (168^3 ≤ n ∨ d*(10000*prim (factors n).card) ≤ n) := by
    by_cases hb : 168^3 ≤ n
    · exact ⟨by omega, Or.inl hb⟩
    obtain ⟨k,m,e,_,hk,_⟩ := h.resolve_left hb
    have hkn : k ∣ n := ⟨m,e⟩
    have hlarge : 10000 ≤ k ∧ ∀ p : ℕ, p.Prime → p ∣ k → 256 ≤ p := by
      rcases hk with hk|⟨s,hs,hp,hl⟩
      · refine ⟨hk.2,fun p hpr hpk => ?_⟩
        have he := ((Nat.dvd_prime hk.1).mp hpk).resolve_left hpr.ne_one
        omega
      · apply analytic_product hs hp
        · rcases hl with h|h|h <;> omega
        intro p hm
        rcases hl with h|h|h <;> have := h.2 p hm <;> omega
    exact ⟨hlarge.1.trans (Nat.le_of_dvd hn hkn),
      Or.inr (factor_bound hn (lt_of_not_ge hb) hd hdn hlarge.1 hkn hlarge.2)⟩
  obtain ⟨t,hl,hu,hm,hf,hsharp⟩ := window hsize.1 hsize.2 hd hdn ha
  refine ⟨t,hl,hu,hm,?_,hsharp⟩
  intro p hp hp5 hpn hpt
  apply hf p _ hpt
  refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩,hp5,?_⟩
  by_cases hb : 168^3 ≤ n
  · exact Or.inl hb
  right
  by_contra! hge
  have ht : 0 < t := by by_contra!; simp [show t=0 by omega] at hl; omega
  have := Nat.pow_le_pow_left (hge.trans (Nat.le_of_dvd ht hpt)) 3
  omega
