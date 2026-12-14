import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

-- Credit: @para1lel
/- The divisors of 27·11·13·19·29 represent every sum in the interval from
19 to four fifths of this product. Residue digits preserve the interval
when increasing exponents. For a fresh prime the quotient may instead
be reduced by at most four, allowing the last carry even when the prime
is large. Geometric bounds and a finite prime-power computation exclude
the six small positive sums missing from this interval. -/
namespace Tail29
open Finset ArithmeticFunction

private def Rep (n t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n) ∧ ∑ i ∈ s, i = t

private lemma enlarge {n m a : ℕ} (h : Rep n a) (d : n ∣ m) : Rep m a := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,fun i hi => (hs i hi).trans d, he⟩

private def reachable : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => reachable ds t || (decide (d ≤ t) && reachable ds (t-d))

private lemma reachable_sound {ds : List ℕ} {t : ℕ} (nd : ds.Nodup)
    (h : reachable ds t = true) : ∃ s : Finset ℕ, (∀ i ∈ s, i ∈ ds) ∧ ∑ i ∈ s, i = t := by
  induction ds generalizing t with
  | nil => simp [reachable] at h; exact ⟨∅, by simp, by simp [h]⟩
  | cons d ds ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nd
    simp only [reachable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle,h⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      exact ⟨s,fun i hi => List.mem_cons_of_mem _ (hs i hi),he⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      refine ⟨insert d s, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs i hi)
      · rw [sum_insert (fun hm => hd (hs d hm)), he, Nat.add_sub_of_le hle]

private lemma join {n m p a b : ℕ} (hp : 0 < p) (fresh : ¬ p ∣ n)
    (dv : n ∣ m) (ha : Rep n a) (hb : Rep m b) : Rep (m*p) (a+b*p) := by
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,ht,hf⟩ := hb
  have dis : Disjoint s (t.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro i hi him
    obtain ⟨j,_,rfl⟩ := mem_image.mp him
    exact fresh ((Nat.dvd_mul_left p j).trans (hs _ hi))
  refine ⟨s ∪ t.image (· * p), ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (hs i hi).trans (dv.trans (Nat.dvd_mul_right _ _))
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mul_dvd_mul_right (ht j hj) p
  · rw [sum_union dis, sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h),
        ← sum_mul, he, hf]

private lemma contradict_weird {n x : ℕ} (hw : n.Weird) (hn : 0 < n)
    (he : (∑ i ∈ n.properDivisors, i) = n+x) (hx : x < n) (h : Rep n x) : False := by
  obtain ⟨s,hs,hsum⟩ := h
  have sub : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
    exact Nat.mem_properDivisors.mpr ⟨hs i hi,by omega⟩
  have hd := sum_sdiff sub (f := fun i => i)
  exact hw.2 ⟨hn,n.properDivisors \ s,sdiff_subset,by omega⟩

private lemma prime_step {n p q i : ℕ} (pp : p.Prime) (h : ¬ p ∣ n) (hq : 0 < q) (qp : q < p) :
    ¬ p ∣ n*q^i := by
  rw [pp.dvd_mul]
  exact not_or_intro h (fun hd => Nat.not_dvd_of_pos_of_lt hq qp (pp.dvd_of_dvd_pow hd))

private def Span (L n : ℕ) : Prop := ∀ t, L ≤ t → 5*t ≤ 4*n → Rep n t

private def Window (L n b u : ℕ) : Prop := ∀ t, L ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

private def certificate (L n : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, u => decide (4*n ≤ 5*u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ n ∧ d + (L-1) ≤ u) && certificate L n ds d (u+d)

private lemma extend {ds : List ℕ} {L n b u : ℕ} (w : Window L n b u)
    (h : certificate L n ds b u = true) : Span L n := by
  induction ds generalizing b u with
  | nil =>
    simp only [certificate, decide_eq_true_eq] at h
    intro t lo hi
    obtain ⟨s,hs,he⟩ := w t lo (by omega)
    exact ⟨s,fun i hi => (hs i hi).1,he⟩
  | cons d ds ih =>
    simp only [certificate, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hbd,hd,hdu⟩,hc⟩ := h
    apply ih _ hc
    intro t lo hi
    by_cases ht : t ≤ u
    · obtain ⟨s,hs,he⟩ := w t lo ht
      exact ⟨s,fun i hi => ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩,he⟩
    obtain ⟨s,hs,he⟩ := w (t-d) (by omega) (by omega)
    refine ⟨insert d s,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨hd,le_rfl⟩
      · exact ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩
    · rw [sum_insert (fun hm => hbd.not_ge (hs d hm).2),he]
      omega

private lemma seed : Span 19 2127411 := by
  let ds : List ℕ := [1,3,9,11,13,19,27]
  have cert : ∀ t : Fin 65, 19 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 2127411 ∧ i ≤ 27 := by decide
  apply extend (ds := [29,33,39,57,87,99,117,143,171,209,247,261,297,319,351,377,429,513,551,627,741,783,957,1131,1287,1653,1881,2223,2717,2871,3393,3861,4147,4959,5643,6061,6669,7163,8151,8613,10179,12441,14877,18183,21489,24453,37323,54549,64467,73359,78793,111969,163647,193401,236379,709137])
      (b := 27) (u := 64) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma low {B y : ℕ} (dv : 2127411 ∣ B) (hy : y < 19) :
    ∃ k ≤ 4, k ≤ y ∧ Rep B (y-k) := by
  let ds : List ℕ := [1,3,9,11,13]
  have cert : ∀ y : Fin 19, ∃ k : Fin 5, k.val ≤ y.val ∧ reachable ds (y.val-k.val) = true := by
    decide +kernel
  obtain ⟨k,he,hr⟩ := cert ⟨y,hy⟩
  have sound : ∀ i ∈ ds, i ∣ 2127411 := by decide +kernel
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨k.val,by omega,he,s,fun i hi => (sound i (hs i hi)).trans dv,h⟩

private def Missing (x : ℕ) : Prop :=
  x = 2 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 18

private instance (x : ℕ) : Decidable (Missing x) := by unfold Missing; infer_instance

private lemma small {x n : ℕ} (dv : 2127411 ∣ n) (hx : x < 19) (good : ¬Missing x) : Rep n x := by
  let ds : List ℕ := [1,3,9,11,13]
  have cert : ∀ y : Fin 19, ¬Missing y.val → reachable ds y.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 2127411 := by decide +kernel
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨x,hx⟩ good)
  exact ⟨s,fun i hi => (sound i (hs i hi)).trans dv,h⟩

private lemma digit3 (t : ℕ) : ∃ d ≤ 48, d%3 = t%3 ∧ Rep 78793 d := by
  let ds : List ℕ := [1,11]
  have cert : ∀ i : Fin 3, ∃ v : Fin 49, v.val%3 = i.val ∧ reachable ds v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%3,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 78793 := by decide +kernel
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

private lemma digit11 (t : ℕ) : ∃ d ≤ 48, d%11 = t%11 ∧ Rep 193401 d := by
  let ds : List ℕ := [1,3,9,13,19]
  have cert : ∀ i : Fin 11, ∃ v : Fin 49, v.val%11 = i.val ∧ reachable ds v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%11,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 193401 := by decide +kernel
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

private lemma digit13 (t : ℕ) : ∃ d ≤ 48, d%13 = t%13 ∧ Rep 163647 d := by
  let ds : List ℕ := [1,3,9,11,19]
  have cert : ∀ i : Fin 13, ∃ v : Fin 49, v.val%13 = i.val ∧ reachable ds v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%13,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 163647 := by decide +kernel
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

private lemma digit19 (t : ℕ) : ∃ d ≤ 48, d%19 = t%19 ∧ Rep 111969 d := by
  let ds : List ℕ := [1,3,9,11,13]
  have cert : ∀ i : Fin 19, ∃ v : Fin 49, v.val%19 = i.val ∧ reachable ds v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%19,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 111969 := by decide +kernel
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

private lemma digit29 (t : ℕ) : ∃ d ≤ 48, d%29 = t%29 ∧ Rep 73359 d := by
  let ds : List ℕ := [1,3,9,11,13,19]
  have cert : ∀ i : Fin 29, ∃ v : Fin 49, v.val%29 = i.val ∧ reachable ds v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%29,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 73359 := by decide +kernel
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

private lemma repeat_power {L n m p : ℕ} (seed : Span L m) (hp : 0 < p)
    (fresh : ¬p ∣ n) (div : n ∣ m) (wide : 5*(L*p+48) ≤ 4*m)
    (digit : ∀ t, ∃ d ≤ 48, d%p = t%p ∧ Rep n d) (i : ℕ) : Span L (m*p^i) := by
  induction i with
  | zero => simpa using seed
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t lo hi
    by_cases small : 5*t ≤ 4*(m*p^i)
    · exact enlarge (ih t lo small) (Nat.dvd_mul_right _ _)
    have big := wide.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hp i)))
    obtain ⟨d,hd,he,rep⟩ := digit t
    have le : d ≤ t := by omega
    have dl : p ∣ t-d := (Nat.modEq_iff_dvd' le).mp he
    have lower : L ≤ (t-d)/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have upper : 5*((t-d)/p) ≤ 4*(m*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,Nat.div_mul_cancel dl,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi
    have r := join hp fresh (div.trans (Nat.dvd_mul_right _ _)) rep (ih _ lower upper)
    rwa [Nat.div_mul_cancel dl,Nat.add_sub_of_le le] at r

private lemma grow {B p : ℕ} (seed : Span 19 B) (dv : 2127411 ∣ B) (hp : 0 < p) (fresh : ¬p ∣ B)
    (wide : 5*(5*p+19) ≤ 4*B) (i : ℕ) : Span 19 (B*p^i) := by
  induction i with
  | zero => simpa using seed
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t lo hi
    have hrem := Nat.mod_lt (t-19) hp
    have hu : 5*((t-19)/p) ≤ 4*(B*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi)
    have eq : 19+(t-19)%p+(t-19)/p*p = t := by
      rw [add_assoc,mul_comm ((t-19)/p),Nat.mod_add_div,Nat.add_sub_of_le lo]
    have d := Nat.dvd_mul_right B (p^i)
    obtain ⟨k,hk,hq,h⟩ : ∃ k ≤ 4, k ≤ (t-19)/p ∧ Rep (B*p^i) ((t-19)/p-k) := by
      by_cases big : 19 ≤ (t-19)/p
      · exact ⟨0,by decide,Nat.zero_le _,ih _ big hu⟩
      exact low (dv.trans d) (by omega)
    have kp := Nat.mul_le_mul_right p hk
    have lower := Nat.mul_le_mul_right p hq
    have eq' : 19+(t-19)%p+k*p+((t-19)/p-k)*p = t := by
      rw [Nat.sub_mul]
      omega
    exact eq' ▸ join hp fresh d (seed (19+(t-19)%p+k*p) (by omega) (by omega)) h

private def weight (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => weight p i + p^(i+1)

private lemma expansion (p i : ℕ) : weight p i = ∑ j ∈ range (i+1), p^j := by
  induction i with
  | zero => simp [weight]
  | succ i ih => rw [sum_range_succ,weight,ih]

private lemma sigma_step {n p : ℕ} (pp : p.Prime) (fresh : ¬p ∣ n) (i : ℕ) :
    sigma 1 (n*p^i) = sigma 1 n * weight p i := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (pp.coprime_pow_of_not_dvd fresh).gcd_eq_one,
      sigma_one_apply_prime_pow pp,expansion]

private lemma exact_ratio (p i : ℕ) : weight p i*p+1 = weight p i+p*p^i := by
  induction i with
  | zero => simp [weight,add_comm]
  | succ i ih =>
    rw [weight,add_mul,add_right_comm,ih,mul_comm p (p^i),← pow_succ,mul_comm p (p^(i+1))]

private lemma single_ratio {p a i : ℕ} (hp : 0 < p) (ha : a ≤ p) :
    weight p i*(a-1) ≤ a*p^i := by
  have H : weight p i*(p-1) ≤ p*p^i := by
    have eq := exact_ratio p i
    rw [Nat.mul_sub,mul_one]; omega
  have h : p*(a-1) ≤ (p-1)*a := by rw [Nat.mul_sub,Nat.sub_mul,mul_one,one_mul]; omega
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = weight p i*(p*(a-1)) := by ring
    _ ≤ weight p i*((p-1)*a) := Nat.mul_le_mul_left _ h
    _ = weight p i*(p-1)*a := by rw [mul_assoc]
    _ ≤ p*p^i*a := Nat.mul_le_mul_right _ H
    _ = _ := by ring

private lemma proper_bound {n f g : ℕ} (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (hf : 0 < f) (hg : 1 < g) (dv : f*g ∣ n) : sigma 1 f < 2*f := by
  have sub : f < n := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd pos dv)
    simpa using Nat.mul_lt_mul_of_pos_left hg hf
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ g).trans dv,sub⟩)
  unfold Nat.Deficient at de
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma positive (p i : ℕ) : 0 < weight p i := by
  induction i with
  | zero => simp [weight]
  | succ i ih => rw [weight]; omega

private lemma extend_base {m p v : ℕ} (h : Span 19 m ∧ 2127411 ∣ m ∧ 2127411 ≤ m)
    (hp : 0 < p) (up : p ≤ 29) (fresh : ¬ p ∣ v) (div : v ∣ 2127411)
    (digit : ∀ t, ∃ d ≤ 48, d%p = t%p ∧ Rep v d) (i : ℕ) :
    Span 19 (m*p^i) ∧ 2127411 ∣ m*p^i ∧ 2127411 ≤ m*p^i := by
  have big := h.2.2
  exact ⟨repeat_power h.1 hp fresh (div.trans h.2.1) (by omega) digit i,dvd_mul_of_dvd_left h.2.1 _,
    big.trans (Nat.le_mul_of_pos_right _ (pow_pos hp i))⟩

private lemma first {a b c d e : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    Span 19 (3^a*11^b*13^c*19^d*29^e) ∧ 2127411 ∣ 3^a*11^b*13^c*19^d*29^e ∧
    2127411 ≤ 3^a*11^b*13^c*19^d*29^e := by
  have h₀ : Span 19 2127411 ∧ 2127411 ∣ 2127411 ∧ 2127411 ≤ 2127411 := ⟨seed,dvd_refl _,le_rfl⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ a)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ b)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ c)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ d)
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ e)
  have h₁ := extend_base (p := 3) (v := 78793) h₀ (by decide) (by decide) (by decide) (by decide) digit3 a
  have h₂ := extend_base (p := 11) (v := 193401) h₁ (by decide) (by decide) (by decide) (by decide) digit11 b
  have h₃ := extend_base (p := 13) (v := 163647) h₂ (by decide) (by decide) (by decide) (by decide) digit13 c
  have h₄ := extend_base (p := 19) (v := 111969) h₃ (by decide) (by decide) (by decide) (by decide) digit19 d
  have h₅ := extend_base (p := 29) (v := 73359) h₄ (by decide) (by decide) (by decide) (by decide) digit29 e
  rw [show 3^(3+a)*11^(1+b)*13^(1+c)*19^(1+d)*29^(1+e) = 2127411*3^a*11^b*13^c*19^d*29^e by ring]
  exact h₅

private lemma too_large {a b c d e i j k p q r x u v w : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (hu : u ≤ p) (hv : v ≤ q) (hw : w ≤ r)
    (u1 : 1 < u) (v1 : 1 < v) (w1 : 1 < w)
    (h : 3*11*13*19*29*u*v*w ≤ 2*(2*10*12*18*28*(u-1)*(v-1)*(w-1)))
    (eq : weight 3 a*weight 11 b*weight 13 c*weight 19 d*weight 29 e*weight p i*weight q j*weight r k = 2*(3^a*11^b*13^c*19^d*29^e)*p^i*q^j*r^k+x) (pos : 0 < x) : False := by
  have H : (weight 3 a*weight 11 b*weight 13 c*weight 19 d*weight 29 e*weight p i*weight q j*weight r k)*(2*10*12*18*28*(u-1)*(v-1)*(w-1)) ≤
      (3*11*13*19*29*u*v*w)*(3^a*11^b*13^c*19^d*29^e*p^i*q^j*r^k) := by
    rw [mul_mul_mul_comm (weight 3 a*weight 11 b*weight 13 c*weight 19 d*weight 29 e*weight p i*weight q j),
        mul_mul_mul_comm (3*11*13*19*29*u*v),
        mul_mul_mul_comm (weight 3 a*weight 11 b*weight 13 c*weight 19 d*weight 29 e*weight p i),
        mul_mul_mul_comm (3*11*13*19*29*u),
        mul_mul_mul_comm (weight 3 a*weight 11 b*weight 13 c*weight 19 d*weight 29 e),
        mul_mul_mul_comm (3*11*13*19*29),
        mul_mul_mul_comm (weight 3 a*weight 11 b*weight 13 c*weight 19 d),
        mul_mul_mul_comm (3*11*13*19),
        mul_mul_mul_comm (weight 3 a*weight 11 b*weight 13 c),
        mul_mul_mul_comm (3*11*13),
        mul_mul_mul_comm (weight 3 a*weight 11 b),
        mul_mul_mul_comm (3*11),
        mul_mul_mul_comm (weight 3 a),
        mul_mul_mul_comm (3)]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (single_ratio (p := 3) (i := a) (by decide) le_rfl) (single_ratio (p := 11) (i := b) (by decide) le_rfl)) (single_ratio (p := 13) (i := c) (by decide) le_rfl)) (single_ratio (p := 19) (i := d) (by decide) le_rfl)) (single_ratio (p := 29) (i := e) (by decide) le_rfl)) (single_ratio pp.pos hu)) (single_ratio qp.pos hv)) (single_ratio rp.pos hw))
  have large : 0 < 2*10*12*18*28*(u-1)*(v-1)*(w-1) := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have R := H.trans (Nat.mul_le_mul_right _ h)
  rw [mul_right_comm 2 (2*10*12*18*28*(u-1)*(v-1)*(w-1))] at R
  simp only [mul_assoc] at eq
  have h' := le_of_mul_le_mul_right R large
  simp only [mul_assoc] at h'
  omega

private lemma bounds {a b c d e i j k p q r x : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (hp : 41 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    (eq : weight 3 a*weight 11 b*weight 13 c*weight 19 d*weight 29 e*weight p i*weight q j*weight r k = 2*(3^a*11^b*13^c*19^d*29^e)*p^i*q^j*r^k+x) (pos : 0 < x) : p ≤ 129 := by
  by_contra! h
  exact too_large pp qp rp h (show 130 ≤ q by omega) (show 130 ≤ r by omega)
      (by decide) (by decide) (by decide) (by decide) eq pos
private lemma exponents {a b c d e i j k p q r : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (hp : 41 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (size : 3^a*11^b*13^c*19^d*29^e*p^i*q^j*r^k < 10^21) :
    a ≤ 23 ∧ b ≤ 10 ∧ c ≤ 9 ∧ d ≤ 8 ∧ e ≤ 7 ∧ i ≤ 7 ∧ j ≤ 7 ∧ k ≤ 7 := by
  have x0 : 3^3 ≤ 3^a := (Nat.pow_le_pow_left (by decide : 3 ≤ 3) _).trans (Nat.pow_le_pow_right (by decide) ha)
  have x1 : 11^1 ≤ 11^b := (Nat.pow_le_pow_left (by decide : 11 ≤ 11) _).trans (Nat.pow_le_pow_right (by decide) hb)
  have x2 : 13^1 ≤ 13^c := (Nat.pow_le_pow_left (by decide : 13 ≤ 13) _).trans (Nat.pow_le_pow_right (by decide) hc)
  have x3 : 19^1 ≤ 19^d := (Nat.pow_le_pow_left (by decide : 19 ≤ 19) _).trans (Nat.pow_le_pow_right (by decide) hd)
  have x4 : 29^1 ≤ 29^e := (Nat.pow_le_pow_left (by decide : 29 ≤ 29) _).trans (Nat.pow_le_pow_right (by decide) he)
  have x5 : 41^1 ≤ p^i := (Nat.pow_le_pow_left (by omega : 41 ≤ p) _).trans (Nat.pow_le_pow_right (by omega) hi)
  have x6 : 41^1 ≤ q^j := (Nat.pow_le_pow_left (by omega : 41 ≤ q) _).trans (Nat.pow_le_pow_right (by omega) hj)
  have x7 : 41^1 ≤ r^k := (Nat.pow_le_pow_left (by omega : 41 ≤ r) _).trans (Nat.pow_le_pow_right (by omega) hk)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    have y : 3^24 ≤ 3^a := (Nat.pow_le_pow_left (by decide : 3 ≤ 3) _).trans (Nat.pow_le_pow_right (by decide) h)
    exact (by decide : ¬3^24*11^1*13^1*19^1*29^1*41^1*41^1*41^1 < 10^21) ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul y x1) x2) x3) x4) x5) x6) x7).trans_lt size)
  · by_contra! h
    have y : 11^11 ≤ 11^b := (Nat.pow_le_pow_left (by decide : 11 ≤ 11) _).trans (Nat.pow_le_pow_right (by decide) h)
    exact (by decide : ¬3^3*11^11*13^1*19^1*29^1*41^1*41^1*41^1 < 10^21) ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul x0 y) x2) x3) x4) x5) x6) x7).trans_lt size)
  · by_contra! h
    have y : 13^10 ≤ 13^c := (Nat.pow_le_pow_left (by decide : 13 ≤ 13) _).trans (Nat.pow_le_pow_right (by decide) h)
    exact (by decide : ¬3^3*11^1*13^10*19^1*29^1*41^1*41^1*41^1 < 10^21) ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul x0 x1) y) x3) x4) x5) x6) x7).trans_lt size)
  · by_contra! h
    have y : 19^9 ≤ 19^d := (Nat.pow_le_pow_left (by decide : 19 ≤ 19) _).trans (Nat.pow_le_pow_right (by decide) h)
    exact (by decide : ¬3^3*11^1*13^1*19^9*29^1*41^1*41^1*41^1 < 10^21) ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul x0 x1) x2) y) x4) x5) x6) x7).trans_lt size)
  · by_contra! h
    have y : 29^8 ≤ 29^e := (Nat.pow_le_pow_left (by decide : 29 ≤ 29) _).trans (Nat.pow_le_pow_right (by decide) h)
    exact (by decide : ¬3^3*11^1*13^1*19^1*29^8*41^1*41^1*41^1 < 10^21) ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul x0 x1) x2) x3) y) x5) x6) x7).trans_lt size)
  · by_contra! h
    have y : 41^8 ≤ p^i := (Nat.pow_le_pow_left (by omega : 41 ≤ p) _).trans (Nat.pow_le_pow_right (by omega) h)
    exact (by decide : ¬3^3*11^1*13^1*19^1*29^1*41^8*41^1*41^1 < 10^21) ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul x0 x1) x2) x3) x4) y) x6) x7).trans_lt size)
  · by_contra! h
    have y : 41^8 ≤ q^j := (Nat.pow_le_pow_left (by omega : 41 ≤ q) _).trans (Nat.pow_le_pow_right (by omega) h)
    exact (by decide : ¬3^3*11^1*13^1*19^1*29^1*41^1*41^8*41^1 < 10^21) ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul x0 x1) x2) x3) x4) x5) y) x7).trans_lt size)
  · by_contra! h
    have y : 41^8 ≤ r^k := (Nat.pow_le_pow_left (by omega : 41 ≤ r) _).trans (Nat.pow_le_pow_right (by omega) h)
    exact (by decide : ¬3^3*11^1*13^1*19^1*29^1*41^1*41^1*41^8 < 10^21) ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul x0 x1) x2) x3) x4) x5) x6) y).trans_lt size)


private lemma room {a b c d e i j p q : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hp : 41 ≤ p) (pq : p+2 ≤ q)
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    100000000000 ≤ 3^a*11^b*13^c*19^d*29^e*p^i*q^j ∨ (18 ∣ 2*(3^a*11^b*13^c*19^d*29^e*p^i*q^j) ∧ 18 ∣ weight 3 a*weight 11 b*weight 13
        c*weight 19 d*weight 29 e*weight p i*weight q j) ∨
    (19 ∣ 2*(3^a*11^b*13^c*19^d*29^e*p^i*q^j) ∧ 19 ∣ weight 3 a*weight 11 b*weight 13 c*weight 19 d*weight 29 e*weight p i*weight q j) := by
  have hp' := hp.trans (Nat.le_self_pow (show 0 < i from hi).ne' p)
  have hq' := (by omega : 43 ≤ q).trans (Nat.le_self_pow (show 0 < j from hj).ne' q)
  have h3 : 3^3 ≤ 3^a := Nat.pow_le_pow_right (by decide) ha
  have h11 := Nat.le_self_pow (show 0 < b from hb).ne' 11
  have h13 := Nat.le_self_pow (show 0 < c from hc).ne' 13
  have h19 := Nat.le_self_pow (show 0 < d from hd).ne' 19
  have h29 := Nat.le_self_pow (show 0 < e from he).ne' 29
  have d18 : 18 ∣ 2*(3^a*11^b*13^c*19^d*29^e*p^i*q^j) := by
    have d : 9 ∣ 3^a := pow_dvd_pow 3 (by omega : 2 ≤ a)
    exact Nat.mul_dvd_mul (dvd_refl 2) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _) _) _) _) _)
  by_cases es : e = 1
  · by_cases bs : b = 1
    · refine Or.inr (Or.inl ⟨d18,?_⟩)
      subst b e
      have L : 3 ∣ weight 3 a*weight 11 1*weight 13 c*weight 19 d :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 3 ∣ weight 11 1) _) _) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul L (by decide : 6 ∣ weight 29 1)) _) _
    by_cases bb : b = 2
    · subst b
      refine Or.inr (Or.inr ⟨?_,?_⟩)
      · have dv : 19 ∣ 19^d := dvd_pow_self 19 (by omega)
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dv _) _) _) _) _
      · have dv : 19 ∣ weight 11 2 := by decide
        exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right dv _) _) _) _) _) _)
    have h11' := Nat.pow_le_pow_right (by decide : 0 < 11) (by omega : 3 ≤ b)
    exact Or.inl ((by decide : 100000000000 ≤ 3^3*11^3*13*19*29*41*43).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h11') h13) h19) h29) hp') hq'))
  have h29' := Nat.pow_le_pow_right (by decide : 0 < 29) (by omega : 2 ≤ e)
  exact Or.inl ((by decide : 100000000000 ≤ 3^3*11*13*19*29^2*41*43).trans
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h11) h13) h19) h29') hp') hq'))

private lemma carry {F t o : ℕ} (large : 2127411 ≤ F) (tp : t.Prime) (ft : ¬ t ∣ F)
    (ht : 41 ≤ t) (ho : 0 < o) (size : F*t^o < 10^21) (hw : Nat.Weird (F*t^o))
    (prim : ∀ d ∈ (F*t^o).properDivisors, d.Deficient)
    (room : 100000000000 ≤ F ∨ (18 ∣ 2*F ∧ 18 ∣ sigma 1 F) ∨ (19 ∣ 2*F ∧ 19 ∣ sigma 1 F)) :
    5*(5*t+19) ≤ 4*F ∧ ∃ x, 0 < x ∧ 5*x ≤ 4*(F*t^o) ∧
    (∑ i ∈ (F*t^o).properDivisors, i) = F*t^o+x ∧ sigma 1 F*weight t o = 2*F*t^o+x := by
  have pos := Nat.mul_pos (show 0 < F by omega) (pow_pos tp.pos o)
  have dep := proper_bound pos prim (show 0 < F by omega)
    (tp.one_lt.trans_le (Nat.le_self_pow ho.ne' t)) (dvd_refl _)
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le h.le
  have sig := sigma_step tp ft o
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,he] at sig
  have eq : 2*F*t^o+x = sigma 1 F*weight t o := by rw [mul_assoc]; omega
  have ab : 2*F*t^o < sigma 1 F*weight t o := by rw [mul_assoc]; omega
  have frac : (2*F*t^o+x)*(t-1) ≤ sigma 1 F*(t*t^o) := by
    rw [eq,mul_assoc]
    exact Nat.mul_le_mul_left _ (single_ratio tp.pos le_rfl)
  have aux (gap : sigma 1 F + 18 ≤ 2*F) : 5*(5*t+19) ≤ 4*F := by
    have h : 2*F*(t-1) < sigma 1 F*t := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le (t^o))
      rw [mul_right_comm,mul_assoc (sigma 1 F)]
      exact (Nat.mul_lt_mul_of_pos_right ab (by omega : 0 < t-1)).trans_le (by rwa [eq] at frac)
    rw [Nat.mul_sub,mul_one] at h
    have h' := Nat.mul_le_mul_right t gap
    rw [add_mul] at h'
    omega
  have carry : 5*(5*t+19) ≤ 4*F := by
    rcases room with big|⟨two,multiple⟩|⟨two,multiple⟩
    · have hbig := (Nat.mul_le_mul big (Nat.le_self_pow ho.ne' _)).trans_lt size
      omega
    · have gd := Nat.dvd_sub two multiple
      have ge := Nat.le_of_dvd (Nat.sub_pos_of_lt dep) gd
      exact aux (by omega)
    · have gd := Nat.dvd_sub two multiple
      have ge := Nat.le_of_dvd (Nat.sub_pos_of_lt dep) gd
      exact aux (by omega)
  have cap : 5*x ≤ 4*(F*t^o) := by
    have hi := frac.trans (Nat.mul_le_mul_right _ dep.le)
    rw [add_mul,mul_right_comm (2*F),← mul_assoc (2*F) t] at hi
    have div : 5 ≤ t-1 := by omega
    have le := Nat.mul_le_mul_left x div
    rw [Nat.mul_sub,mul_one,Nat.sub_mul] at hi
    rw [mul_assoc 2 F (t^o)] at hi
    clear * - hi le
    omega
  exact ⟨carry,x,by omega,cap,he,eq.symm⟩

private def last (T M : ℕ) : Bool :=
  decide (M ≤ T) ||
    (([2,5,6,7,8,18] : List ℕ).all (fun x => T%(M-T) != x%(M-T)) &&
      let u := T/(M-T)+1
      decide (2*10^21 ≤ M*u^2) || (List.range' 2 6).all fun i =>
        decide (¬Missing (T*weight u i - M*u^i)))

private lemma terminal {T M u i x : ℕ} (miss : Missing x)
    (hh : 19 ≤ T) (hu : 0 < u) (hi : 0 < i) (ui : i ≤ 7)
    (size : M*u^i < 2*10^21) (eq : T*weight u i = M*u^i+x) (chk : last T M = true) : False := by
  have hx : x < 19 := by unfold Missing at miss; omega
  have hle : T < M := by
    by_contra! bad
    have h := Nat.mul_le_mul_right (u^i) bad
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [weight,mul_add] at eq
    simp only [Nat.succ_eq_add_one] at eq h
    have := Nat.le_mul_of_pos_right T (positive u j)
    omega
  simp only [last,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne] at chk
  obtain ⟨rem,d⟩ := chk.resolve_left hle.not_ge
  by_cases simple : i = 1
  · subst i
    simp [weight,mul_add] at eq
    have he : T = (M-T)*u+x := by rw [Nat.sub_mul]; omega
    have hr : T%(M-T) = x%(M-T) := by
      conv_lhs => lhs; rw [he]
      rw [Nat.mul_add_mod_self_left]
    have mem : x ∈ ([2,5,6,7,8,18] : List ℕ) := by simpa [Missing] using miss
    exact rem x mem hr
  have pos : 0 < M-T := by omega
  have lo : T/(M-T) < u := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [mul_comm]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    rw [show 2+j = j+2 by omega] at eq
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (u^(j+1)))
    rw [mul_assoc (M-T),mul_comm u,← pow_succ,Nat.sub_mul]
    rw [weight,weight,mul_add,mul_add] at eq
    rw [show j+1+1 = j+2 by omega] at *
    have := Nat.le_mul_of_pos_right T (positive u j)
    omega
  have ub : u ≤ T/(M-T)+1 := by
    have h : M*(u-1) ≤ T*u := by
      apply le_of_mul_le_mul_right _ (pow_pos hu i)
      rw [mul_right_comm M,mul_assoc T]
      exact (Nat.mul_le_mul_right _ (show M*u^i ≤ T*weight u i by omega)).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (single_ratio hu (le_refl u)))
    have hh' : (M-T)*(u-1) ≤ T := by
      rw [Nat.sub_mul,Nat.mul_sub T,mul_one]
      omega
    have h' := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact hh' : (u-1)*(M-T) ≤ T)
    omega
  have et : T/(M-T)+1 = u := by omega
  rw [et] at d
  have sz := (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hu (by omega : 2 ≤ i))).trans_lt size
  have mem : i ∈ List.range' 2 6 := by simp; omega
  have ex := d.resolve_left sz.not_ge i mem
  rw [eq,Nat.add_sub_cancel_left] at ex
  exact ex miss

private def candidates (b : ℕ) : List ℕ :=
  (List.range' 41 (b-41)).filter fun p => p.gcd (Nat.factorial 19) == 1

private lemma candidate {p b : ℕ} (pp : p.Prime) (hp : 41 ≤ p) (hb : p < b) :
    p ∈ candidates b := by
  have cop : p.gcd (Nat.factorial 19) = 1 :=
    pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
  rw [candidates,List.mem_filter,List.mem_range']
  exact ⟨⟨p-41,by omega,by omega⟩, by simp [cop]⟩

private def eligible (T M : ℕ) : Bool :=
  let g := T.gcd M
  72%g == 0 || 5%g == 0 || 7%g == 0

private lemma keep {x T M V W : ℕ} (miss : Missing x) (eq : T*V = M*W+x) :
    eligible T M = true := by
  have dv : T.gcd M ∣ x :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right T M) W)).mp
      (eq ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_left T M) V : T.gcd M ∣ M*W+x)
  simp only [eligible,Bool.or_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero]
  have h : x ∣ 72 ∨ x ∣ 5 ∨ x ∣ 7 := by
    rcases miss with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rcases h with h|h|h
  · exact .inl (.inl (dv.trans h))
  · exact .inl (.inr (dv.trans h))
  · exact .inr (dv.trans h)

private lemma pair_bound {T M q r j k x : ℕ} (hq : 29 ≤ q) (qr : q+2 ≤ r)
    (eq : T*weight q j*weight r k = M*q^j*r^k+x) (pos : 0 < x) (lt : T < M) :
    (M-T)*q < 2*M := by
  have lq : 0 < q := by omega
  have lr : 0 < r := by omega
  have hh : T*weight q j*weight r k*((q-1)*(q-1)) ≤ T*((q*q^j)*(q*r^k)) := by
    rw [mul_assoc T (weight q j),mul_assoc T, mul_mul_mul_comm (weight q j)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (single_ratio lq le_rfl) (single_ratio lr (by omega)))
  have hw : M*((q-1)*(q-1)) < T*(q*q) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (q^j*r^k))
    calc
      _ = M*q^j*r^k*((q-1)*(q-1)) := by ring
      _ < T*weight q j*weight r k*((q-1)*(q-1)) := by
        rw [eq]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
      _ ≤ _ := by convert hh using 1; ring
  have cut : M*(q*q) < T*(q*q) + 2*M*q := by
    calc
      _ ≤ M*((q-1)*(q-1))+2*M*q := by
        obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega)
        rw [hu,Nat.add_sub_cancel_left]
        have he : M*((1+u)*(1+u)) + M = M*(u*u) + 2*M*(1+u) := by ring
        omega
      _ < _ := Nat.add_lt_add_right hw _
  apply lt_of_mul_lt_mul_right _ lq.le
  rw [mul_assoc, Nat.sub_mul]
  have : T*(q*q) ≤ M*(q*q) := Nat.mul_le_mul_right _ lt.le
  omega

private def block (a b : ℕ) : Bool :=
  (List.range' 1 9).all fun c =>
  (List.range' 1 8).all fun d => (List.range' 1 7).all fun e =>
    let M := 2*(3^a*11^b*13^c*19^d*29^e)
    let T := weight 3 a*weight 11 b*weight 13 c*weight 19 d*weight 29 e
    decide (2*10^21 ≤ M*41^3 ∨ eligible T M ≠ true) ||
    (candidates 130).all fun p => (List.range' 1 7).all fun i =>
      let U := T*weight p i
      let N := M*p^i
      decide (2*10^21 ≤ N*p^2 ∨ eligible U N ≠ true ∨ N ≤ U) ||
      (decide (2*10^21 ≤ N*751^2 ∨ 2*N < (N-U)*751) &&
      (candidates (min 751 (2*N/(N-U)+1))).all fun q => decide (q ≤ p) ||
      (List.range' 1 7).all fun j =>
        decide (2*10^21 ≤ N*q^j*q) || last (U*weight q j) (N*q^j))

private def verify (a : ℕ) : Bool := (List.range' 1 10).all (block a)

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8000 in
private lemma checked (a : ℕ) (ha : 3 ≤ a) (ua : a ≤ 23) : verify a = true := by
  have h3 : verify 3 = true := by
    have u1 : block 3 1 = true := by decide +kernel
    have u2 : block 3 2 = true := by decide +kernel
    have u3 : block 3 3 = true := by decide +kernel
    have u4 : block 3 4 = true := by decide +kernel
    have u5 : block 3 5 = true := by decide +kernel
    have u6 : block 3 6 = true := by decide +kernel
    have u7 : block 3 7 = true := by decide +kernel
    have u8 : block 3 8 = true := by decide +kernel
    have u9 : block 3 9 = true := by decide +kernel
    have u10 : block 3 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 3) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h4 : verify 4 = true := by
    have u1 : block 4 1 = true := by decide +kernel
    have u2 : block 4 2 = true := by decide +kernel
    have u3 : block 4 3 = true := by decide +kernel
    have u4 : block 4 4 = true := by decide +kernel
    have u5 : block 4 5 = true := by decide +kernel
    have u6 : block 4 6 = true := by decide +kernel
    have u7 : block 4 7 = true := by decide +kernel
    have u8 : block 4 8 = true := by decide +kernel
    have u9 : block 4 9 = true := by decide +kernel
    have u10 : block 4 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 4) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h5 : verify 5 = true := by
    have u1 : block 5 1 = true := by decide +kernel
    have u2 : block 5 2 = true := by decide +kernel
    have u3 : block 5 3 = true := by decide +kernel
    have u4 : block 5 4 = true := by decide +kernel
    have u5 : block 5 5 = true := by decide +kernel
    have u6 : block 5 6 = true := by decide +kernel
    have u7 : block 5 7 = true := by decide +kernel
    have u8 : block 5 8 = true := by decide +kernel
    have u9 : block 5 9 = true := by decide +kernel
    have u10 : block 5 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 5) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h6 : verify 6 = true := by
    have u1 : block 6 1 = true := by decide +kernel
    have u2 : block 6 2 = true := by decide +kernel
    have u3 : block 6 3 = true := by decide +kernel
    have u4 : block 6 4 = true := by decide +kernel
    have u5 : block 6 5 = true := by decide +kernel
    have u6 : block 6 6 = true := by decide +kernel
    have u7 : block 6 7 = true := by decide +kernel
    have u8 : block 6 8 = true := by decide +kernel
    have u9 : block 6 9 = true := by decide +kernel
    have u10 : block 6 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 6) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h7 : verify 7 = true := by
    have u1 : block 7 1 = true := by decide +kernel
    have u2 : block 7 2 = true := by decide +kernel
    have u3 : block 7 3 = true := by decide +kernel
    have u4 : block 7 4 = true := by decide +kernel
    have u5 : block 7 5 = true := by decide +kernel
    have u6 : block 7 6 = true := by decide +kernel
    have u7 : block 7 7 = true := by decide +kernel
    have u8 : block 7 8 = true := by decide +kernel
    have u9 : block 7 9 = true := by decide +kernel
    have u10 : block 7 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 7) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h8 : verify 8 = true := by
    have u1 : block 8 1 = true := by decide +kernel
    have u2 : block 8 2 = true := by decide +kernel
    have u3 : block 8 3 = true := by decide +kernel
    have u4 : block 8 4 = true := by decide +kernel
    have u5 : block 8 5 = true := by decide +kernel
    have u6 : block 8 6 = true := by decide +kernel
    have u7 : block 8 7 = true := by decide +kernel
    have u8 : block 8 8 = true := by decide +kernel
    have u9 : block 8 9 = true := by decide +kernel
    have u10 : block 8 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 8) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h9 : verify 9 = true := by
    have u1 : block 9 1 = true := by decide +kernel
    have u2 : block 9 2 = true := by decide +kernel
    have u3 : block 9 3 = true := by decide +kernel
    have u4 : block 9 4 = true := by decide +kernel
    have u5 : block 9 5 = true := by decide +kernel
    have u6 : block 9 6 = true := by decide +kernel
    have u7 : block 9 7 = true := by decide +kernel
    have u8 : block 9 8 = true := by decide +kernel
    have u9 : block 9 9 = true := by decide +kernel
    have u10 : block 9 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 9) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h10 : verify 10 = true := by
    have u1 : block 10 1 = true := by decide +kernel
    have u2 : block 10 2 = true := by decide +kernel
    have u3 : block 10 3 = true := by decide +kernel
    have u4 : block 10 4 = true := by decide +kernel
    have u5 : block 10 5 = true := by decide +kernel
    have u6 : block 10 6 = true := by decide +kernel
    have u7 : block 10 7 = true := by decide +kernel
    have u8 : block 10 8 = true := by decide +kernel
    have u9 : block 10 9 = true := by decide +kernel
    have u10 : block 10 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 10) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h11 : verify 11 = true := by
    have u1 : block 11 1 = true := by decide +kernel
    have u2 : block 11 2 = true := by decide +kernel
    have u3 : block 11 3 = true := by decide +kernel
    have u4 : block 11 4 = true := by decide +kernel
    have u5 : block 11 5 = true := by decide +kernel
    have u6 : block 11 6 = true := by decide +kernel
    have u7 : block 11 7 = true := by decide +kernel
    have u8 : block 11 8 = true := by decide +kernel
    have u9 : block 11 9 = true := by decide +kernel
    have u10 : block 11 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 11) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h12 : verify 12 = true := by
    have u1 : block 12 1 = true := by decide +kernel
    have u2 : block 12 2 = true := by decide +kernel
    have u3 : block 12 3 = true := by decide +kernel
    have u4 : block 12 4 = true := by decide +kernel
    have u5 : block 12 5 = true := by decide +kernel
    have u6 : block 12 6 = true := by decide +kernel
    have u7 : block 12 7 = true := by decide +kernel
    have u8 : block 12 8 = true := by decide +kernel
    have u9 : block 12 9 = true := by decide +kernel
    have u10 : block 12 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 12) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h13 : verify 13 = true := by
    have u1 : block 13 1 = true := by decide +kernel
    have u2 : block 13 2 = true := by decide +kernel
    have u3 : block 13 3 = true := by decide +kernel
    have u4 : block 13 4 = true := by decide +kernel
    have u5 : block 13 5 = true := by decide +kernel
    have u6 : block 13 6 = true := by decide +kernel
    have u7 : block 13 7 = true := by decide +kernel
    have u8 : block 13 8 = true := by decide +kernel
    have u9 : block 13 9 = true := by decide +kernel
    have u10 : block 13 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 13) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h14 : verify 14 = true := by
    have u1 : block 14 1 = true := by decide +kernel
    have u2 : block 14 2 = true := by decide +kernel
    have u3 : block 14 3 = true := by decide +kernel
    have u4 : block 14 4 = true := by decide +kernel
    have u5 : block 14 5 = true := by decide +kernel
    have u6 : block 14 6 = true := by decide +kernel
    have u7 : block 14 7 = true := by decide +kernel
    have u8 : block 14 8 = true := by decide +kernel
    have u9 : block 14 9 = true := by decide +kernel
    have u10 : block 14 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 14) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h15 : verify 15 = true := by
    have u1 : block 15 1 = true := by decide +kernel
    have u2 : block 15 2 = true := by decide +kernel
    have u3 : block 15 3 = true := by decide +kernel
    have u4 : block 15 4 = true := by decide +kernel
    have u5 : block 15 5 = true := by decide +kernel
    have u6 : block 15 6 = true := by decide +kernel
    have u7 : block 15 7 = true := by decide +kernel
    have u8 : block 15 8 = true := by decide +kernel
    have u9 : block 15 9 = true := by decide +kernel
    have u10 : block 15 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 15) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h16 : verify 16 = true := by
    have u1 : block 16 1 = true := by decide +kernel
    have u2 : block 16 2 = true := by decide +kernel
    have u3 : block 16 3 = true := by decide +kernel
    have u4 : block 16 4 = true := by decide +kernel
    have u5 : block 16 5 = true := by decide +kernel
    have u6 : block 16 6 = true := by decide +kernel
    have u7 : block 16 7 = true := by decide +kernel
    have u8 : block 16 8 = true := by decide +kernel
    have u9 : block 16 9 = true := by decide +kernel
    have u10 : block 16 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 16) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h17 : verify 17 = true := by
    have u1 : block 17 1 = true := by decide +kernel
    have u2 : block 17 2 = true := by decide +kernel
    have u3 : block 17 3 = true := by decide +kernel
    have u4 : block 17 4 = true := by decide +kernel
    have u5 : block 17 5 = true := by decide +kernel
    have u6 : block 17 6 = true := by decide +kernel
    have u7 : block 17 7 = true := by decide +kernel
    have u8 : block 17 8 = true := by decide +kernel
    have u9 : block 17 9 = true := by decide +kernel
    have u10 : block 17 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 17) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h18 : verify 18 = true := by
    have u1 : block 18 1 = true := by decide +kernel
    have u2 : block 18 2 = true := by decide +kernel
    have u3 : block 18 3 = true := by decide +kernel
    have u4 : block 18 4 = true := by decide +kernel
    have u5 : block 18 5 = true := by decide +kernel
    have u6 : block 18 6 = true := by decide +kernel
    have u7 : block 18 7 = true := by decide +kernel
    have u8 : block 18 8 = true := by decide +kernel
    have u9 : block 18 9 = true := by decide +kernel
    have u10 : block 18 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 18) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h19 : verify 19 = true := by
    have u1 : block 19 1 = true := by decide +kernel
    have u2 : block 19 2 = true := by decide +kernel
    have u3 : block 19 3 = true := by decide +kernel
    have u4 : block 19 4 = true := by decide +kernel
    have u5 : block 19 5 = true := by decide +kernel
    have u6 : block 19 6 = true := by decide +kernel
    have u7 : block 19 7 = true := by decide +kernel
    have u8 : block 19 8 = true := by decide +kernel
    have u9 : block 19 9 = true := by decide +kernel
    have u10 : block 19 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 19) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h20 : verify 20 = true := by
    have u1 : block 20 1 = true := by decide +kernel
    have u2 : block 20 2 = true := by decide +kernel
    have u3 : block 20 3 = true := by decide +kernel
    have u4 : block 20 4 = true := by decide +kernel
    have u5 : block 20 5 = true := by decide +kernel
    have u6 : block 20 6 = true := by decide +kernel
    have u7 : block 20 7 = true := by decide +kernel
    have u8 : block 20 8 = true := by decide +kernel
    have u9 : block 20 9 = true := by decide +kernel
    have u10 : block 20 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 20) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h21 : verify 21 = true := by
    have u1 : block 21 1 = true := by decide +kernel
    have u2 : block 21 2 = true := by decide +kernel
    have u3 : block 21 3 = true := by decide +kernel
    have u4 : block 21 4 = true := by decide +kernel
    have u5 : block 21 5 = true := by decide +kernel
    have u6 : block 21 6 = true := by decide +kernel
    have u7 : block 21 7 = true := by decide +kernel
    have u8 : block 21 8 = true := by decide +kernel
    have u9 : block 21 9 = true := by decide +kernel
    have u10 : block 21 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 21) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h22 : verify 22 = true := by
    have u1 : block 22 1 = true := by decide +kernel
    have u2 : block 22 2 = true := by decide +kernel
    have u3 : block 22 3 = true := by decide +kernel
    have u4 : block 22 4 = true := by decide +kernel
    have u5 : block 22 5 = true := by decide +kernel
    have u6 : block 22 6 = true := by decide +kernel
    have u7 : block 22 7 = true := by decide +kernel
    have u8 : block 22 8 = true := by decide +kernel
    have u9 : block 22 9 = true := by decide +kernel
    have u10 : block 22 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 22) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  have h23 : verify 23 = true := by
    have u1 : block 23 1 = true := by decide +kernel
    have u2 : block 23 2 = true := by decide +kernel
    have u3 : block 23 3 = true := by decide +kernel
    have u4 : block 23 4 = true := by decide +kernel
    have u5 : block 23 5 = true := by decide +kernel
    have u6 : block 23 6 = true := by decide +kernel
    have u7 : block 23 7 = true := by decide +kernel
    have u8 : block 23 8 = true := by decide +kernel
    have u9 : block 23 9 = true := by decide +kernel
    have u10 : block 23 10 = true := by decide +kernel
    change ([1,2,3,4,5,6,7,8,9,10] : List ℕ).all (block 23) = true
    simp only [List.all_cons,List.all_nil,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,Bool.and_self]
  interval_cases a
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23

private lemma large_weight (p i : ℕ) : p^i ≤ weight p i := by
  cases i with
  | zero => simp [weight]
  | succ i => rw [weight]; exact Nat.le_add_left _ _

set_option maxHeartbeats 2000000 in
private lemma avoid {a b c d e i j k p q r x : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (hp : 41 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (ph : p ≤ 129) (pos : 0 < x)
    (deficient : weight 3 a*weight 11 b*weight 13 c*weight 19 d*weight 29 e*weight p i < 2*(3^a*11^b*13^c*19^d*29^e)*p^i) (size :
        3^a*11^b*13^c*19^d*29^e*p^i*q^j*r^k < 10^21)
    (eq : weight 3 a*weight 11 b*weight 13 c*weight 19 d*weight 29 e*weight p i*weight q j*weight r k = 2*(3^a*11^b*13^c*19^d*29^e)*p^i*q^j*r^k+x) : ¬Missing x := by
  intro miss
  obtain ⟨ua,ub,uc,ud,ue,ui,uj,uk⟩ := exponents ha hb hc hd he pp qp rp hp pq qr hi hj hk size
  let T := weight 3 a*weight 11 b*weight 13 c*weight 19 d*weight 29 e
  let M := 2*(3^a*11^b*13^c*19^d*29^e)
  have posp := Nat.le_self_pow (show 0 < i from hi).ne' p
  have posq := Nat.le_self_pow (show 0 < j from hj).ne' q
  have posr := Nat.le_self_pow (show 0 < k from hk).ne' r
  have full : M*p^i*q^j*r^k < 2*10^21 := by
    simpa only [M,mul_assoc] using Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  have s₀ : M*41^3 < 2*10^21 := by
    rw [show 41^3 = 41*41*41 by decide]
    rw [mul_assoc (M*p^i),mul_assoc M] at full
    rw [mul_assoc 41]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))).trans_lt full
  have s₁ : M*p^i*p^2 < 2*10^21 := by
    rw [sq]
    rw [mul_assoc (M*p^i)] at full
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))).trans_lt full
  have s₂ : M*p^i*q^j*q < 2*10^21 :=
    (Nat.mul_le_mul_left _ (show q ≤ r^k by omega)).trans_lt full
  have e₀ : eligible T M = true := by
    apply keep (V := weight p i*weight q j*weight r k) (W := p^i*q^j*r^k) miss
    simpa only [T,M,mul_assoc] using eq
  have e₁ : eligible (T*weight p i) (M*p^i) = true := by
    apply keep (V := weight q j*weight r k) (W := q^j*r^k) miss
    simpa only [T,M,mul_assoc] using eq
  have H := checked a ha ua
  simp only [verify,block,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at H
  have A := (H b (by simp; omega) c (by simp; omega) d (by simp; omega) e (by simp; omega)).resolve_left
    (not_or_intro s₀.not_ge (not_not.mpr e₀))
  have A' := A p (candidate pp hp (by omega))
  obtain ⟨cap,B⟩ := (A' i (by simp; omega)).resolve_left
    (not_or_intro s₁.not_ge (not_or_intro (not_not.mpr e₁) deficient.not_ge))
  have qh : q < 751 := by
    by_contra! bad
    rcases cap with cap|cap
    · have too := Nat.mul_le_mul_left (M*p^i) (Nat.pow_le_pow_left bad 2)
      rw [sq q] at too
      rw [← mul_assoc] at too
      have small := (Nat.mul_le_mul_right q (Nat.mul_le_mul_left (M*p^i) posq)).trans_lt s₂
      exact (cap.trans too).not_gt small
    · have pa := pair_bound (by omega : 29 ≤ q) qr eq pos deficient
      exact cap.not_ge ((Nat.mul_le_mul_left _ bad).trans pa.le)
  have exactBound : q < 2*(M*p^i)/(M*p^i - T*weight p i)+1 := by
    have pa := pair_bound (by omega : 29 ≤ q) qr eq pos deficient
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt deficient)).mpr
      (by rw [mul_comm]; exact pa.le))
  have C := (B q (candidate qp (by omega) (lt_min qh exactBound))).resolve_left (by omega)
  have D := (C j (by simp; omega)).resolve_left s₂.not_ge
  refine terminal miss ?_ rp.pos hk uk full eq D
  have w3 : 9 ≤ weight 3 a := ((by decide : 9 ≤ 3^3).trans (Nat.pow_le_pow_right (by decide) ha)).trans (large_weight _ _)
  have w11 : 11 ≤ weight 11 b := (Nat.le_self_pow (show 0 < b from hb).ne' 11).trans (large_weight _ _)
  have w := (show 19 ≤ 9*11 by decide).trans (Nat.mul_le_mul w3 w11)
  exact (((((w.trans (Nat.le_mul_of_pos_right _ (positive 13 c))).trans (Nat.le_mul_of_pos_right _ (positive 19 d))).trans
      (Nat.le_mul_of_pos_right _ (positive 29 e))).trans (Nat.le_mul_of_pos_right _ (positive p i))).trans (Nat.le_mul_of_pos_right _
      (positive q j)))

private lemma prefix_sigma (a b c d e : ℕ) : sigma 1 (3^a*11^b*13^c*19^d*29^e) = weight 3 a*weight 11 b*weight 13 c*weight 19 d*weight 29 e := by
  have f11 : ¬ 11 ∣ 3^a :=
    (fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) ((by decide +kernel : 3 < 11)) ((by decide : Nat.Prime 11).dvd_of_dvd_pow h))
  have f13 : ¬ 13 ∣ 3^a*11^b :=
    (prime_step (by decide : Nat.Prime 13) (fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) ((by decide : 3 < 13)) ((by decide :
        Nat.Prime 13).dvd_of_dvd_pow h)) (by decide : 0 < 11) (by decide))
  have f19 : ¬ 19 ∣ 3^a*11^b*13^c :=
    (prime_step (by decide : Nat.Prime 19) (prime_step (by decide : Nat.Prime 19) (fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 <
        3) ((by decide : 3 < 19)) ((by decide : Nat.Prime 19).dvd_of_dvd_pow h)) (by decide : 0 < 11) (by decide)) (by decide : 0 <
        13) (by decide))
  have f29 : ¬ 29 ∣ 3^a*11^b*13^c*19^d :=
    (prime_step (by decide : Nat.Prime 29) (prime_step (by decide : Nat.Prime 29) (prime_step (by decide : Nat.Prime 29) (fun h =>
        Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) ((by decide : 3 < 29)) ((by decide : Nat.Prime 29).dvd_of_dvd_pow h)) (by decide
        : 0 < 11) (by decide)) (by decide : 0 < 13) (by decide)) (by decide : 0 < 19) (by decide))
  rw [sigma_step (by decide : Nat.Prime 29) f29, sigma_step (by decide : Nat.Prime 19) f19,
      sigma_step (by decide : Nat.Prime 13) f13, sigma_step (by decide : Nat.Prime 11) f11,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3), expansion 3]

private lemma fresh {a b c d e p : ℕ} (pp : p.Prime) (hp : 41 ≤ p) : ¬ p ∣ 3^a*11^b*13^c*19^d*29^e :=
  (prime_step pp (prime_step pp (prime_step pp (prime_step pp (fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) ((by omega : 3 <
      p)) (pp.dvd_of_dvd_pow h)) (by decide : 0 < 11) (by omega)) (by decide : 0 < 13) (by omega)) (by decide : 0 < 19) (by omega))
      (by decide : 0 < 29) (by omega))

private lemma middle {a b c d e p q r i j k : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hp : 41 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (size : 3^a*11^b*13^c*19^d*29^e*p^i*q^j*r^k < 10^21) :
    5*(5*q+19) ≤ 4*(3^a*11^b*13^c*19^d*29^e*p^i) := by
  have h3 : 3^3 ≤ 3^a := Nat.pow_le_pow_right (by decide) (by omega)
  have h11 := Nat.le_self_pow (show 0 < b from hb).ne' 11
  have h13 := Nat.le_self_pow (show 0 < c from hc).ne' 13
  have h19 := Nat.le_self_pow (show 0 < d from hd).ne' 19
  have h29 := Nat.le_self_pow (show 0 < e from he).ne' 29
  have hp' := hp.trans (Nat.le_self_pow (show 0 < i from hi).ne' p)
  have l : 3^3*11*13*19*29*41 ≤ 3^a*11^b*13^c*19^d*29^e*p^i :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h11) h13) h19) h29) hp')
  have qsmall : q < 4000000 := by
    by_contra! hq
    have qq := hq.trans (Nat.le_self_pow (show 0 < j from hj).ne' q)
    have rr := (show 4000000 ≤ r by omega).trans (Nat.le_self_pow (show 0 < k from hk).ne' r)
    exact (by decide : ¬ 3^3*11*13*19*29*41*4000000*4000000 < 10^21)
      ((Nat.mul_le_mul (Nat.mul_le_mul l qq) rr).trans_lt size)
  omega

set_option maxHeartbeats 2000000 in
private lemma impossible {a b c d e i j k p q r : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (hp : 41 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (size : 3^a*11^b*13^c*19^d*29^e*p^i*q^j*r^k < 10^21) (hw : Nat.Weird (3^a*11^b*13^c*19^d*29^e*p^i*q^j*r^k))
    (prim : ∀ v ∈ (3^a*11^b*13^c*19^d*29^e*p^i*q^j*r^k).properDivisors, v.Deficient) : False := by
  have fp : ¬ p ∣ 3^a*11^b*13^c*19^d*29^e := fresh pp hp
  have fq : ¬ q ∣ 3^a*11^b*13^c*19^d*29^e*p^i := prime_step qp (fresh qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 3^a*11^b*13^c*19^d*29^e*p^i*q^j :=
    prime_step rp (prime_step rp (fresh rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have sig : sigma 1 (3^a*11^b*13^c*19^d*29^e*p^i*q^j) = weight 3 a*weight 11 b*weight 13 c*weight 19 d*weight 29 e*weight p i*weight q j := by
    rw [sigma_step qp fq,sigma_step pp fp,prefix_sigma]
  obtain ⟨h₀,dv,large⟩ := first ha hb hc hd he
  have h₁ := large.trans (Nat.le_mul_of_pos_right _ (pow_pos pp.pos i))
  have h₂ := h₁.trans (Nat.le_mul_of_pos_right _ (pow_pos qp.pos j))
  obtain ⟨wide,x,pos,cap,hx,eq⟩ := carry h₂ rp fr (by omega) hk size hw prim (by
    rw [sig]
    exact room ha hb hc hd he hp pq hi hj)
  rw [sig,← mul_assoc 2 _ (q^j),← mul_assoc 2 _ (p^i)] at eq
  have ph := bounds pp qp rp hp pq qr eq pos
  have width := middle ha hb hc hd he hp pq qr hi hj hk size
  have fit : weight 3 a*weight 11 b*weight 13 c*weight 19 d*weight 29 e*weight p i < 2*(3^a*11^b*13^c*19^d*29^e)*p^i := by
    have hq := Nat.le_self_pow (show 0 < j from hj).ne' q
    have hr := Nat.le_self_pow (show 0 < k from hk).ne' r
    have dep := proper_bound (show 0 < 3^a*11^b*13^c*19^d*29^e*p^i*q^j*r^k by omega) prim
      (show 0 < 3^a*11^b*13^c*19^d*29^e*p^i by omega)
      (show 1 < q^j by omega) (Nat.dvd_mul_right _ (r^k))
    rw [sigma_step pp fp,prefix_sigma,← mul_assoc 2] at dep
    exact dep
  have hm := avoid ha hb hc hd he pp qp rp hp pq qr hi hj hk ph pos fit size eq
  have d₁ := dvd_mul_of_dvd_left dv (p^i)
  have d₂ := dvd_mul_of_dvd_left d₁ (q^j)
  apply contradict_weird hw (by omega) hx (by omega)
  by_cases h : 19 ≤ x
  · have hpowers := grow h₀ dv pp.pos fp (by omega) i
    have hqpowers := grow hpowers d₁ qp.pos fq width j
    exact grow hqpowers d₂ rp.pos fr wide k x h cap
  exact small (dvd_mul_of_dvd_left d₂ (r^k)) (by omega) hm

end Tail29
open Tail29

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro xs ys h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr,and_true] at hys
  obtain ⟨cut,_,pp,_,hi,pq,_,qp,_,hj,qr,_,rp,_,hk⟩ := hys
  have hp : 41 ≤ p := by
    by_contra! h
    have no : ∀ z : Fin 41, 39 ≤ z.val → ¬z.val.Prime := by decide +kernel
    exact no ⟨p,h⟩ cut pp
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨l₁,a⟩,_,⟨_,rfl,ha,_⟩,⟨⟨l₂,b⟩,_,⟨_,rfl,hb,_⟩,
    ⟨⟨l₃,c⟩,_,⟨_,rfl,hc,_⟩,⟨⟨l₄,d⟩,_,⟨_,rfl,hd,_⟩,
    ⟨⟨l₅,e⟩,_,⟨_,rfl,he,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc]
  exact impossible ha hb hc hd he pp qp rp hp pq qr hi hj hk
