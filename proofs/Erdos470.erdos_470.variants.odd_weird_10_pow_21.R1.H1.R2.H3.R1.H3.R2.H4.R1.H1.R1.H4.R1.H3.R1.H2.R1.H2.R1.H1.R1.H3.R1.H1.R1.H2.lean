import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

-- Credit: @para1lel
/- The interval of subset sums from the divisors of 315 has a gap near 315.
Transfer units between 421 and q to span that gap, then lift by base-prime
expansions. The same transfers give a digit set even when 421 or q is
repeated. Geometric-series bounds restrict q,r,s and the last prime t.
For a small positive excess the final power of t is tested by a remainder
or by the unique possible quotient for repeated powers. -/
namespace Five421
open Finset ArithmeticFunction

private def Rep (n t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n) ∧ ∑ i ∈ s, i = t

private def Span (P : ℕ → Prop) (l u : ℕ) : Prop :=
  ∀ t, l ≤ t → t ≤ u → P t

private lemma zero (n : ℕ) : Rep n 0 := ⟨∅,by simp,by simp⟩

private lemma one (n : ℕ) : Rep n 1 := ⟨{1},by simp,by simp⟩

private lemma enlarge {n m a : ℕ} (h : Rep n a) (d : n ∣ m) : Rep m a := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,fun i hi => (hs i hi).trans d, he⟩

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

private def initial : List ℕ := [1,3,5,7,9,15]

private def Window (b u : ℕ) : Prop := ∀ t, 3 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 315 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 15 37 := by
  have cert : ∀ t : Fin 38, 3 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 315 ∧ i ≤ 15 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 315 ∧ 306 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 315 ∧ d + 2 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Window 314 306 := by
  induction ds generalizing b u with
  | nil =>
    simp only [certificate, decide_eq_true_eq] at h
    intro t lo hi
    obtain ⟨s,hs,he⟩ := w t lo (hi.trans h.2)
    exact ⟨s, fun i hi => ⟨(hs i hi).1, by have := (hs i hi).2; omega⟩, he⟩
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

private lemma initial_span : Window 314 306 :=
  extend (ds := [21,35,45,63,105]) start (by decide)

private lemma low : Span (Rep 315) 3 306 := by
  intro t lo hi
  obtain ⟨s,h,e⟩ := initial_span t lo hi
  exact ⟨s, fun i hi => (h i hi).1, e⟩

private lemma high : Span (Rep 315) 318 621 := by
  intro t lo hi
  obtain ⟨s,h,e⟩ := initial_span (t-315) (by omega) (by omega)
  refine ⟨insert 315 s, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact dvd_refl _
    · exact (h i hi).1
  · rw [sum_insert (by intro hi; have := (h 315 hi).2; omega), e]
    omega

/-- Consecutive translates touch whenever the step fits in the width. -/
private lemma sweep {P : ℕ → Prop} {l u d a b : ℕ} (ab : a ≤ b) (width : l+d ≤ u+1)
    (hit : ∀ k, a ≤ k → k ≤ b → ∀ t, l ≤ t → t ≤ u → P (t+k*d)) :
    Span P (l+a*d) (u+b*d) := by
  induction b, ab using Nat.le_induction with
  | base =>
    intro t lo hi
    have h := hit a le_rfl le_rfl (t-a*d) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : a*d ≤ t)] at h
  | succ k hk ih =>
    intro t lo hi
    by_cases ht : t ≤ u+k*d
    · exact ih (fun i ha hb => hit i ha (by omega)) t lo ht
    rw [Nat.succ_mul] at hi
    have h := hit (k+1) (by omega) le_rfl (t-(k*d+d)) (by omega) (by omega)
    rwa [Nat.succ_mul,Nat.sub_add_cancel (by omega : k*d+d ≤ t)] at h

private def Two (p q t : ℕ) : Prop :=
  ∃ x y z, Rep 315 x ∧ Rep 315 y ∧ Rep 315 z ∧ t = x+y*p+z*q

/-- For a remainder in [307,317], move one or six units from the p to the q
coefficient. This lowers the remainder to the first interval. -/
private lemma bridge {p q a b : ℕ} (hp : 421 ≤ p) (pq : p+2 ≤ q) (hq : q ≤ 556)
    (ha : (9 ≤ a ∧ a ≤ 306) ∨ (324 ≤ a ∧ a ≤ 621))
    (hb : (3 ≤ b ∧ b ≤ 300) ∨ (318 ≤ b ∧ b ≤ 615)) :
    ∀ t, 3 ≤ t → t ≤ 621 → Two p q (t+a*p+b*q) := by
  have A : ∀ k, k ≤ 6 → Rep 315 (a-k) := by
    intro k hk
    rcases ha with ha|ha
    · exact low _ (by omega) (by omega)
    · exact high _ (by omega) (by omega)
  have B : ∀ k, k ≤ 6 → Rep 315 (b+k) := by
    intro k hk
    rcases hb with hb|hb
    · exact low _ (by omega) (by omega)
    · exact high _ (by omega) (by omega)
  intro t lo hi
  by_cases h : t ≤ 306 ∨ 318 ≤ t
  · refine ⟨t,a,b,?_,A 0 (by decide),B 0 (by decide),rfl⟩
    exact h.elim (low t lo) (fun h' => high t h' hi)
  by_cases small : q < p+12
  · refine ⟨t-6*(q-p),a-6,b+6,low _ (by omega) (by omega),A 6 (by decide),B 6 (by decide),?_⟩
    have := Nat.mul_le_mul_right p (show 6 ≤ a by omega)
    rw [Nat.add_mul,Nat.sub_mul]
    omega
  refine ⟨t-(q-p),a-1,b+1,low _ (by omega) (by omega),A 1 (by decide),B 1 (by decide),?_⟩
  have := Nat.mul_le_mul_right p (show 1 ≤ a by omega)
  rw [Nat.add_mul,Nat.sub_mul,one_mul,one_mul]
  omega

private lemma band {p q b c : ℕ} (hp : 421 ≤ p) (pq : p+2 ≤ q) (hq : q ≤ 556)
    (bc : (b = 3 ∧ c = 300) ∨ (b = 318 ∧ c = 615)) :
    Span (Two p q) (3+9*p+b*q) (621+621*p+c*q) := by
  have strip : ∀ a, (9 ≤ a ∧ a ≤ 306) ∨ (324 ≤ a ∧ a ≤ 621) →
      Span (Two p q) (3+a*p+b*q) (621+a*p+c*q) := by
    intro a ha
    refine sweep (by omega) (by omega) ?_
    intro z hz hz' t lo hi
    have h := bridge (b := z) hp pq hq ha (by omega) (t-a*p) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : a*p ≤ t)] at h
  have width : 3+b*q+p ≤ 621+c*q+1 := by
    rcases bc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have h₁ := sweep (P := Two p q) (by decide : 9 ≤ 306) width (by
    intro a ha hb t lo hi
    exact strip a (.inl ⟨ha,hb⟩) _ (by omega) (by omega))
  have h₂ := sweep (P := Two p q) (by decide : 324 ≤ 621) width (by
    intro a ha hb t lo hi
    exact strip a (.inr ⟨ha,hb⟩) _ (by omega) (by omega))
  intro t lo hi
  by_cases small : t ≤ 621+c*q+306*p
  · exact h₁ t (by omega) small
  · apply h₂ t _ (by omega)
    rcases bc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

private lemma pair_span {p q : ℕ} (hp : 421 ≤ p) (pq : p+2 ≤ q) (ph : p ≤ 421) (qh : q ≤ 556) :
    Span (Two p q) 7320 (7320+2*(p*q)) := by
  have h₁ := band (b := 3) (c := 300) hp pq qh (.inl ⟨rfl,rfl⟩)
  have h₂ := band (b := 318) (c := 615) hp pq qh (.inr ⟨rfl,rfl⟩)
  intro t lo hi
  by_cases small : t ≤ 621+621*p+300*q
  · exact h₁ t (by omega) small
  · have h := Nat.mul_le_mul_right q ph
    exact h₂ t (by omega) (by omega)

private def Plus (P : ℕ → Prop) (d t : ℕ) : Prop :=
  ∃ x y, P x ∧ Rep 315 y ∧ t = x+y*d

private lemma add_range {P : ℕ → Prop} {d l u a b : ℕ} (h : Span P l u) (ha : a ≤ b)
    (w : l+d ≤ u+1) (c : Span (Rep 315) a b) : Span (Plus P d) (l+a*d) (u+b*d) :=
  sweep ha w (fun k hk hk' t hl hu => ⟨t,k,h t hl hu,c k hk hk',rfl⟩)

private lemma initial_cover {p q : ℕ} (hp : 421 ≤ p) (pq : p+2 ≤ q)
    (ph : p ≤ 421) (qh : q ≤ 556) (fp : ¬ p ∣ 315) (fq : ¬ q ∣ 315*p) :
    Span (Rep (315*p*q)) 7320 (306*(p*q)) := by
  have pair := pair_span hp pq ph qh
  intro t lo hi
  have split : Plus (Two p q) (p*q) t := by
    by_cases a : 7320+3*(p*q) ≤ t
    · exact add_range pair (by decide) (by omega : 7320+p*q ≤ 7320+2*(p*q)+1) low t a (by omega)
    by_cases b : 7320+p*q ≤ t
    · exact ⟨t-p*q,1,pair _ (by omega) (by omega),one _,by rw [one_mul]; omega⟩
    exact ⟨t,0,pair t lo (by omega),zero _,by simp⟩
  obtain ⟨u,v,⟨x,y,z,hx,hy,hz,rfl⟩,hv,rfl⟩ := split
  have h₁ := join (by omega : 0 < p) fp (dvd_refl _) hx hy
  have h₂ := join (by omega : 0 < p) fp (dvd_refl _) hz hv
  have h₃ := join (by omega : 0 < q) fq (dvd_refl _) h₁ h₂
  convert h₃ using 1
  ring

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

private lemma contradict_weird {n x : ℕ} (hw : n.Weird) (hn : 0 < n)
    (he : (∑ i ∈ n.properDivisors, i) = n+x) (hx : x < n) (h : Rep n x) : False := by
  obtain ⟨s,hs,hsum⟩ := h
  have sub : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
    exact Nat.mem_properDivisors.mpr ⟨hs i hi,by omega⟩
  have hd := sum_sdiff sub (f := fun i => i)
  exact hw.2 ⟨hn,n.properDivisors \ s,sdiff_subset,by omega⟩

private lemma base : sigma 1 315 = 624 := by
  rw [show 315 = 9*5*7 by decide, append_prime (p := 7) (by decide) (by decide),
    append_prime (p := 5) (by decide) (by decide), sigma_one_apply 9,
    show Nat.divisors 9 = {1,3,9} by decide]
  decide

private lemma prime_step {n p q i : ℕ} (pp : p.Prime) (h : ¬ p ∣ n) (hq : 0 < q) (qp : q < p) :
    ¬ p ∣ n*q^i := by
  rw [pp.dvd_mul]
  exact not_or_intro h (fun hd => Nat.not_dvd_of_pos_of_lt hq qp (pp.dvd_of_dvd_pow hd))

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

private lemma positive (p i : ℕ) : 0 < weight p i := by
  induction i with
  | zero => simp [weight]
  | succ i ih => rw [weight]; omega

private lemma larger {p i : ℕ} (hi : 0 < i) : p^i < weight p i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [weight]
  exact Nat.lt_add_of_pos_left (positive p i)

private def Rich (n : ℕ) : Prop := ∀ t, 7320 ≤ t → 5*t ≤ 4*n → Rep n t

private lemma pair_digit {p q : ℕ} (hp : 421 ≤ p) (hp' : p ≤ 556)
    (hq : 421 ≤ q) (hq' : q ≤ 556) (gap : p+10 ≤ q ∨ q+10 ≤ p) (fresh : ¬ q ∣ 315)
    (t : ℕ) : ∃ d ≤ 13000, d%p = t%p ∧ Rep (315*q) d := by
  let a := t%p
  have ha : a < p := Nat.mod_lt _ (by omega)
  have easy : ∀ b ≤ 621, (3 ≤ b ∧ b ≤ 306) ∨ 318 ≤ b → Rep 315 b := by
    intro b hb h
    exact h.elim (fun h => low _ h.1 h.2) (fun h => high _ h hb)
  have add : ∀ k ≤ 3, Rep 315 k → q*k ≤ a+p*k →
      (3 ≤ a+p*k-q*k ∧ a+p*k-q*k ≤ 306) ∨ (318 ≤ a+p*k-q*k ∧ a+p*k-q*k ≤ 621) →
      ∃ d ≤ 13000, d%p = t%p ∧ Rep (315*q) d := by
    intro k hk rep pos hh
    have bound := Nat.mul_le_mul hp' hk
    refine ⟨a+p*k,by omega,by rw [Nat.add_mul_mod_self_left]; exact Nat.mod_mod _ _,?_⟩
    have h := join (by omega : 0 < q) fresh (dvd_refl _) (easy (a+p*k-q*k) (by omega) (by omega)) rep
    rwa [mul_comm k,Nat.sub_add_cancel pos] at h
  by_cases h : a ≤ 2
  · exact ⟨a+p,by omega,by rw [Nat.add_mod_right]; exact Nat.mod_mod _ _,
      enlarge (high _ (by omega) (by omega)) (Nat.dvd_mul_right _ _)⟩
  by_cases h' : a ≤ 306 ∨ 318 ≤ a
  · exact ⟨a,by omega, Nat.mod_mod _ _,enlarge (easy a (by omega) (by omega)) (Nat.dvd_mul_right _ _)⟩
  by_cases h'' : p+12 ≤ q ∨ q+12 ≤ p
  · apply add 1 (by decide) (one _) <;> omega
  apply add 3 (by decide) (low 3 (by decide) (by decide)) <;> omega

private lemma repeat_power {n m p : ℕ} (seed : Rich m) (hp : 0 < p)
    (fresh : ¬p ∣ n) (div : n ∣ m) (wide : 5*(7320*p+13000) ≤ 4*m)
    (digit : ∀ t, ∃ d ≤ 13000, d%p = t%p ∧ Rep n d) (i : ℕ) : Rich (m*p^i) := by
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
    have lower : 7320 ≤ (t-d)/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have upper : 5*((t-d)/p) ≤ 4*(m*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,Nat.div_mul_cancel dl,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi
    have r := join hp fresh (div.trans (Nat.dvd_mul_right _ _)) rep (ih _ lower upper)
    rwa [Nat.div_mul_cancel dl,Nat.add_sub_of_le le] at r

private lemma grow {B p : ℕ} (h : Rich B) (big : 56000000 ≤ B) (pp : p.Prime)
    (ub : p ≤ 3626) (fresh : ¬ p ∣ B) (i : ℕ) : Rich (B*p^i) ∧ 56000000 ≤ B*p^i := by
  have width := (Nat.mul_le_mul_left 5 (Nat.add_le_add_right (Nat.mul_le_mul_left 7320 ub) 13000)).trans
    ((by decide : 5*(7320*3626+13000) ≤ 4*56000000).trans (Nat.mul_le_mul_left 4 big))
  refine ⟨repeat_power h pp.pos fresh (dvd_refl _) width ?_ i,
    big.trans (Nat.le_mul_of_pos_right _ (pow_pos pp.pos i))⟩
  intro t
  let a := (t+p*7320-7320)%p
  have ha : a < p := Nat.mod_lt _ pp.pos
  have total := (Nat.add_le_add_right (ha.le.trans ub) 7320).trans (by decide : 3626+7320 ≤ 13000)
  have hi := (Nat.mul_le_mul_left 5 total).trans
    ((by decide : 5*13000 ≤ 4*56000000).trans (Nat.mul_le_mul_left 4 big))
  refine ⟨a+7320,total,?_,h _ (Nat.le_add_left _ _) hi⟩
  have ge : 7320 ≤ t+p*7320 := (Nat.le_mul_of_pos_left _ pp.pos).trans (Nat.le_add_left _ _)
  dsimp [a]
  rw [Nat.mod_add_mod,Nat.sub_add_cancel ge,Nat.add_mul_mod_self_left]

private lemma ratio {p q r s t i j k l m a b c d e : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (ha : a ≤ p) (hb : b ≤ q) (hc : c ≤ r) (hd : d ≤ s) (he : e ≤ t) :
    624*weight p i*weight q j*weight r k*weight s l*weight t m*(1*(a-1)*(b-1)*(c-1)*(d-1)*(e-1)) ≤
      (624*a*b*c*d*e)*(1*p^i*q^j*r^k*s^l*t^m) := by
  rw [mul_mul_mul_comm, mul_mul_mul_comm (624*a*b*c*d),
      mul_mul_mul_comm (624*weight p i*weight q j*weight r k), mul_mul_mul_comm (624*a*b*c),
      mul_mul_mul_comm (624*weight p i*weight q j), mul_mul_mul_comm (624*a*b),
      mul_mul_mul_comm (624*weight p i), mul_mul_mul_comm (624*a),
      mul_mul_mul_comm 624  (weight p i), mul_mul_mul_comm 624 a]
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (624*1)) (single_ratio pp.pos ha)) (single_ratio qp.pos hb)) (single_ratio rp.pos hc)) (single_ratio sp.pos hd)) (single_ratio tp.pos he))

private lemma limits {p q r s t i j k l m x : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : p = 421) (pq : 423 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (eq : 624*weight p i*weight q j*weight r k*weight s l*weight t m = 630*p^i*q^j*r^k*s^l*t^m+x) (pos : 0 < x) :
    431 ≤ q ∧ q ≤ 556 ∧ r ≤ 616 ∧ s ≤ 782 ∧ t ≤ 3626 ∧ 5*x ≤ 4*(315*p^i*q^j*r^k*s^l*t^m) := by
  have gap : ∀ n : Fin 439, n.val.Prime → 423 ≤ n.val → n.val = 431 ∨ n.val = 433 := by decide +kernel
  have hq : 431 ≤ q := by
    by_contra! h
    have : q = 431 ∨ q = 433 := gap ⟨q,by omega⟩ qp pq
    omega
  have hs : 439 ≤ s := by
    by_contra! h
    have : s = 431 ∨ s = 433 := gap ⟨s,h⟩ sp (by change 423 ≤ s; omega)
    omega
  simp only [mul_assoc] at eq ⊢
  refine ⟨hq,?_,?_,?_,?_,?_⟩
  · by_contra! h
    have a := ratio (i := i) (j := j) (k := k) (l := l) (m := m) pp qp rp sp tp (show 421 ≤ p by omega) (show 557 ≤ q by omega) (show 557 ≤ r by omega) (show 557 ≤ s by omega) (show 557 ≤ t by omega)
    rw [mul_comm] at a
    simp only [one_mul,mul_assoc] at a
    omega
  · by_contra! h
    have a := ratio (i := i) (j := j) (k := k) (l := l) (m := m) pp qp rp sp tp (show 421 ≤ p by omega) (show 431 ≤ q by omega) (show 617 ≤ r by omega) (show 617 ≤ s by omega) (show 617 ≤ t by omega)
    rw [mul_comm] at a
    simp only [one_mul,mul_assoc] at a
    omega
  · by_contra! h
    have a := ratio (i := i) (j := j) (k := k) (l := l) (m := m) pp qp rp sp tp (show 421 ≤ p by omega) (show 431 ≤ q by omega) (show 433 ≤ r by omega) (show 783 ≤ s by omega) (show 783 ≤ t by omega)
    rw [mul_comm] at a
    simp only [one_mul,mul_assoc] at a
    omega
  · by_contra! h
    have a := ratio (i := i) (j := j) (k := k) (l := l) (m := m) pp qp rp sp tp (show 421 ≤ p by omega) (show 431 ≤ q by omega) (show 433 ≤ r by omega) (show 439 ≤ s by omega) (show 3627 ≤ t by omega)
    rw [mul_comm] at a
    simp only [one_mul,mul_assoc] at a
    omega
  · have a := ratio (i := i) (j := j) (k := k) (l := l) (m := m) pp qp rp sp tp (show 421 ≤ p by omega) (show 431 ≤ q by omega) (show 433 ≤ r by omega) (show 439 ≤ s by omega) (show 441 ≤ t by omega)
    rw [mul_comm] at a
    simp only [one_mul,mul_assoc] at a
    omega

private lemma pow_bound {p a : ℕ} (hp : 421 ≤ p) (ha : 0 < a) :
    421 ≤ p^a ∧ (4 ≤ a → 421^4 ≤ p^a) := by
  exact ⟨hp.trans (Nat.le_self_pow ha.ne' _), fun h =>
    (Nat.pow_le_pow_left hp 4).trans (Nat.pow_le_pow_right (by omega) h)⟩

private lemma exponents {p q r s t i j k l m : ℕ}
    (hp : p = 421) (pq : 423 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (size : 315*p^i*q^j*r^k*s^l*t^m < 10^21) : i ≤ 3 ∧ j ≤ 3 ∧ k ≤ 3 ∧ l ≤ 3 ∧ m ≤ 3 := by
  obtain ⟨pb,p4⟩ := pow_bound (p := p) (by omega) hi
  obtain ⟨qb,q4⟩ := pow_bound (p := q) (by omega) hj
  obtain ⟨rb,r4⟩ := pow_bound (p := r) (by omega) hk
  obtain ⟨sb,s4⟩ := pow_bound (p := s) (by omega) hl
  obtain ⟨tb,t4⟩ := pow_bound (p := t) (by omega) hm
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! h
    exact (by decide : ¬315*421^4*421*421*421*421 < 10^21) ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 315) (p4 h)) qb) rb) sb) tb).trans_lt size)
  · by_contra! h
    exact (by decide : ¬315*421*421^4*421*421*421 < 10^21) ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 315) pb) (q4 h)) rb) sb) tb).trans_lt size)
  · by_contra! h
    exact (by decide : ¬315*421*421*421^4*421*421 < 10^21) ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 315) pb) qb) (r4 h)) sb) tb).trans_lt size)
  · by_contra! h
    exact (by decide : ¬315*421*421*421*421^4*421 < 10^21) ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 315) pb) qb) rb) (s4 h)) tb).trans_lt size)
  · by_contra! h
    exact (by decide : ¬315*421*421*421*421*421^4 < 10^21) ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 315) pb) qb) rb) sb) (t4 h)).trans_lt size)

private def last (T M : ℕ) : Bool :=
  decide (M ≤ T) ||
    (decide (7320 ≤ T%(M-T)) &&
     let u := T/(M-T)+1
     decide (2*10^21 ≤ M*u^2) || (List.range' 2 2).all fun i =>
       decide (T*weight u i ≤ M*u^i ∨ M*u^i+7320 ≤ T*weight u i))

private lemma terminal {T M u i x : ℕ} (posx : 0 < x) (hx : x < 7320)
    (hh : 7320 ≤ T) (hu : 0 < u) (hi : 0 < i) (ui : i ≤ 3)
    (size : M*u^i < 2*10^21) (eq : T*weight u i = M*u^i+x) (chk : last T M = true) : False := by
  have hle : T < M := by
    by_contra! bad
    have h := Nat.mul_le_mul_right (u^i) bad
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [weight,mul_add] at eq
    simp only [Nat.succ_eq_add_one] at eq h
    have := Nat.le_mul_of_pos_right T (positive u j)
    omega
  simp only [last,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at chk
  obtain ⟨rem,d⟩ := chk.resolve_left hle.not_ge
  by_cases simple : i = 1
  · subst i
    simp [weight,mul_add] at eq
    have he : T = (M-T)*u+x := by rw [Nat.sub_mul]; omega
    have hr : T%(M-T) = x%(M-T) := by
      conv_lhs => lhs; rw [he]
      rw [Nat.mul_add_mod_self_left]
    rw [hr] at rem
    exact (Nat.mod_le x (M-T)).not_gt (hx.trans_le rem)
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
  have mem : i ∈ List.range' 2 2 := by simp; omega
  have := d.resolve_left sz.not_ge i mem
  omega

private def candidates (b : ℕ) : List ℕ :=
  (List.range' 431 (b-431)).filter fun p => p.gcd (Nat.factorial 27) == 1

private lemma candidate {p b : ℕ} (pp : p.Prime) (hp : 431 ≤ p) (hb : p < b) :
    p ∈ candidates b := by
  have cop : p.gcd (Nat.factorial 27) = 1 :=
    pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
  rw [candidates,List.mem_filter,List.mem_range']
  exact ⟨⟨p-431,by omega,by omega⟩, by simp [cop]⟩


private def verify (b : ℕ) : Bool :=
  (candidates 557).all fun q => decide (q%17 ≠ b) ||
  (List.range' 1 3).all fun i => (List.range' 1 3).all fun j =>
  (candidates 617).all fun r => decide (r ≤ q) ||
  (List.range' 1 3).all fun k =>
    let M := 630*421^i*q^j*r^k
    decide (2*10^21 ≤ M*r^2) ||
    (candidates 783).all fun s => decide (s ≤ r) ||
    (List.range' 1 3).all fun l =>
      decide (2*10^21 ≤ M*s^l*s) ||
      last (624*weight 421 i*weight q j*weight r k*weight s l) (M*s^l)

set_option maxHeartbeats 600000000 in
set_option maxRecDepth 8000 in
private theorem checked (b : ℕ) (h : b < 17) : verify b = true := by
  have block0 : verify 0 = true := by decide +kernel
  have block1 : verify 1 = true := by decide +kernel
  have block2 : verify 2 = true := by decide +kernel
  have block3 : verify 3 = true := by decide +kernel
  have block4 : verify 4 = true := by decide +kernel
  have block5 : verify 5 = true := by decide +kernel
  have block6 : verify 6 = true := by decide +kernel
  have block7 : verify 7 = true := by decide +kernel
  have block8 : verify 8 = true := by decide +kernel
  have block9 : verify 9 = true := by decide +kernel
  have block10 : verify 10 = true := by decide +kernel
  have block11 : verify 11 = true := by decide +kernel
  have block12 : verify 12 = true := by decide +kernel
  have block13 : verify 13 = true := by decide +kernel
  have block14 : verify 14 = true := by decide +kernel
  have block15 : verify 15 = true := by decide +kernel
  have block16 : verify 16 = true := by decide +kernel
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16

private lemma lower {q r s t i j k l m : ℕ}
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (pq : 431 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (qh : q ≤ 556) (rh : r ≤ 616) (sh : s ≤ 782)
    (size : 315*421^i*q^j*r^k*s^l*t^m < 10^21) {x : ℕ} (eq : 624*weight 421 i*weight q j*weight r k*weight s l*weight t m = 630*421^i*q^j*r^k*s^l*t^m+x) (pos : 0 < x) : 7320 ≤ x := by
  by_contra! hx
  obtain ⟨hi',hj',hk',hl',hm'⟩ := exponents (p := 421) rfl (by omega) qr rs st hi hj hk hl hm size
  have full : 630*421^i*q^j*r^k*s^l*t^m < 2*10^21 := by
    convert Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2) using 1
    ring
  have sk : s ≤ s^l := Nat.le_self_pow hl.ne' _
  have tk : t ≤ t^m := Nat.le_self_pow hm.ne' _
  have short : 630*421^i*q^j*r^k*r^2 < 2*10^21 := by
    rw [sq]
    apply lt_of_le_of_lt _ full
    rw [mul_assoc _ (s^l)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have short' : 630*421^i*q^j*r^k*s^l*s < 2*10^21 :=
    (Nat.mul_le_mul_left _ (show s ≤ t^m by omega)).trans_lt full
  have H := checked (q%17) (Nat.mod_lt _ (by decide))
  simp only [verify,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at H
  have h₁ := (H q (candidate qp pq (by omega))).resolve_left (by simp)
  have h₂ := (h₁ i (by simp; omega) j (by simp; omega) r (candidate rp (by omega) (by omega))).resolve_left (by omega)
  have h₃ := (h₂ k (by simp; omega)).resolve_left short.not_ge
  have h₄ := (h₃ s (candidate sp (by omega) (by omega))).resolve_left (by omega)
  have h₅ := (h₄ l (by simp; omega)).resolve_left short'.not_ge
  refine terminal pos hx ?_ tp.pos hm hm' full eq h₅
  have hw := (Nat.le_self_pow hi.ne' 421).trans (larger (p := 421) hi).le
  exact ((by decide : 7320 ≤ 624*421*1*1*1).trans
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 624) hw) (positive q j)) (positive r k)) (positive s l)))

private lemma pair_power {q i j : ℕ} (qp : q.Prime) (pq : 431 ≤ q) (qh : q ≤ 556)
    (hi : 0 < i) (hj : 0 < j) : Rich (315*421^i*q^j) ∧ 56000000 ≤ 315*421^i*q^j := by
  have pp : Nat.Prime 421 := by decide +kernel
  have fp : ¬421 ∣ 315 := by decide
  have fq : ¬q ∣ 315 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have fpq : ¬421 ∣ 315*q := by
    rw [pp.dvd_mul]
    exact not_or_intro fp (by rw [Nat.prime_dvd_prime_iff_eq pp qp]; omega)
  have fqp : ¬q ∣ 315*421 := by
    rw [qp.dvd_mul]
    exact not_or_intro fq (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h := initial_cover (p := 421) (q := q) (by decide) (by omega) le_rfl qh fp fqp
  have seed : Rich (315*421*q) := by
    intro t lo hi
    exact h t lo (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have w := Nat.mul_le_mul_left (315*421) pq
  have big : 56000000 ≤ 315*421*q := (by decide : 56000000 ≤ 315*421*431).trans w
  have A := repeat_power seed pp.pos fpq
    (by rw [mul_right_comm]; exact Nat.dvd_mul_right _ _)
    ((by decide : 5*(7320*421+13000) ≤ 4*56000000).trans (Nat.mul_le_mul_left _ big))
    (pair_digit (p := 421) (q := q) (by decide) (by decide) (by omega) qh (by omega) fq) i
  have B := big.trans (Nat.le_mul_of_pos_right _ (pow_pos pp.pos i))
  have C := repeat_power A qp.pos fqp
    ((Nat.dvd_mul_right _ q).trans (Nat.dvd_mul_right _ _))
    ((Nat.mul_le_mul_left 5 (Nat.add_le_add_right (Nat.mul_le_mul_left 7320 qh) 13000)).trans
      ((by decide : 5*(7320*556+13000) ≤ 4*56000000).trans (Nat.mul_le_mul_left _ B)))
    (pair_digit (p := q) (q := 421) (by omega) qh (by decide) (by decide) (by omega) fp) j
  rw [show 315*421^(i+1)*q^(j+1) = 315*421*q*421^i*q^j by ring]
  exact ⟨C,B.trans (Nat.le_mul_of_pos_right _ (pow_pos qp.pos j))⟩

set_option maxHeartbeats 1500000 in
private lemma impossible {q r s t i j k l m : ℕ}
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (pq : 423 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (size : 315*421^i*q^j*r^k*s^l*t^m < 10^21) (hw : (315*421^i*q^j*r^k*s^l*t^m).Weird) : False := by
  have pp : Nat.Prime 421 := by decide +kernel
  have fp : ¬421 ∣ 315 := by decide
  have fq : ¬q ∣ 315*421^i :=
    (prime_step qp (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 315) (by omega)) pp.pos (by omega))
  have fr : ¬r ∣ 315*421^i*q^j :=
    (prime_step rp (prime_step rp (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 315) (by omega)) pp.pos (by omega)) qp.pos (by omega))
  have fs : ¬s ∣ 315*421^i*q^j*r^k :=
    (prime_step sp (prime_step sp (prime_step sp (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 315) (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega))
  have ft : ¬t ∣ 315*421^i*q^j*r^k*s^l :=
    (prime_step tp (prime_step tp (prime_step tp (prime_step tp (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 315) (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega))
  have total : (∑ a ∈ (315*421^i*q^j*r^k*s^l*t^m).properDivisors, a) + 315*421^i*q^j*r^k*s^l*t^m =
      624*weight 421 i*weight q j*weight r k*weight s l*weight t m := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
      sigma_step tp ft, sigma_step sp fs, sigma_step rp fr, sigma_step qp fq, sigma_step pp fp, base]
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le h.le
  have pos : 0 < x := by omega
  have eq : 624*weight 421 i*weight q j*weight r k*weight s l*weight t m = 630*421^i*q^j*r^k*s^l*t^m+x := by
    rw [← total,he]
    ring
  obtain ⟨hq,qh,rh,sh,th,upper⟩ := limits pp qp rp sp tp rfl pq qr rs st eq pos
  have lo := lower qp rp sp tp hq qr rs st hi hj hk hl hm qh rh sh size eq pos
  have h₁ := pair_power qp hq qh hi hj
  have h₂ := grow h₁.1 h₁.2 rp (by omega) fr k
  have h₃ := grow h₂.1 h₂.2 sp (by omega) fs l
  have h₄ := grow h₃.1 h₃.2 tp th ft m
  exact contradict_weird hw (by omega) he (by omega) (h₄.1 x lo upper)

end Five421
open Five421

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro xs ys h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨q,j⟩,ys₃,rfl,h₃⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨r,k⟩,⟨s,l⟩,⟨t,m⟩,rfl⟩ := List.length_eq_three.mp h₃
  simp only [List.foldr,and_true] at hys
  obtain ⟨pq,_,qp,_,hj,qr,_,rp,_,hk,rs,_,sp,_,hl,st,_,tp,_,hm⟩ := hys
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨_,rfl,_,ha⟩,⟨⟨b,eb⟩,_,⟨_,rfl,_,hb⟩,
    ⟨⟨c,ec⟩,_,⟨_,rfl,_,hc⟩,⟨⟨p,i⟩,_,⟨_,rfl,hi,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 2 = ea := ha trivial
  obtain rfl : 1 = eb := hb trivial
  obtain rfl : 1 = ec := hc trivial
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← mul_assoc]
  intro size hw _
  exact impossible qp rp sp tp pq qr rs st hi hj hk hl hm size hw
