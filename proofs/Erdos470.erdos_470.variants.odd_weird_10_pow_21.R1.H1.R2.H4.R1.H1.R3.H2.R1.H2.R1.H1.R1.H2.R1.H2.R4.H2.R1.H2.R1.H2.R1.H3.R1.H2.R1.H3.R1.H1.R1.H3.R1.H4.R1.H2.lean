import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- For the prefix D = 3·5·13·19·23·31·43·3023 the sum of proper divisors
is 343309302075. Its middle interval of subset sums scales by p+1 whenever
we append a fresh prime p of moderate size. After two such extensions this
covers the excess σ(n)-2n, except possibly 30. A difference of products
identity reduces that exception to a finite divisibility certificate.
-/
namespace Prefix3023
open Finset ArithmeticFunction

private def Covers (n u : ℕ) : Prop :=
  ∀ t, 31 ≤ t → t ≤ u → ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = t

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

private def initial : List ℕ := [1,3,5,13,15,19,23,31]

private def Window (b u : ℕ) : Prop := ∀ t, 31 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 343387391685 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 31 79 := by
  have cert : ∀ t : Fin 80, 31 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 343387391685 ∧ i ≤ 31 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 343387391685 ∧ 343309302044 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 343387391685 ∧ d + 30 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Covers 343387391685 343309302044 := by
  induction ds generalizing b u with
  | nil =>
    simp only [certificate, decide_eq_true_eq] at h
    intro t lo hi
    obtain ⟨s,hs,he⟩ := w t lo (hi.trans h.2)
    refine ⟨s,?_,he⟩
    intro i hi
    exact Nat.mem_properDivisors.mpr ⟨(hs i hi).1,lt_of_le_of_lt (hs i hi).2 h.1⟩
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma regular : Covers 343387391685 343309302044 := by
  let weights := (([3,5,13,19,23,31,43,3023] : List ℕ).sublists.map List.prod).insertionSort (· ≤ ·)
  exact extend (ds := (weights.drop 8).dropLast) start (by unfold weights; decide +kernel)

/-- A subset and a scaled subset are disjoint because the scale does not divide the base. -/
private lemma attach {n p a b : ℕ} (hp : 0 < p) (fresh : ¬ p ∣ n)
    (ha : ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = a)
    (hb : ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = b) :
    ∃ s ⊆ (n*p).properDivisors, ∑ i ∈ s, i = a + b*p := by
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,ht,hf⟩ := hb
  have dis : Disjoint s (t.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro i hi him
    obtain ⟨j,_,rfl⟩ := mem_image.mp him
    exact fresh ((Nat.dvd_mul_left p j).trans (Nat.mem_properDivisors.mp (hs hi)).1)
  refine ⟨s ∪ t.image (· * p), ?_, ?_⟩
  · intro i hi
    apply Nat.mem_properDivisors.mpr
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (hs hi)
      exact ⟨hd.trans (Nat.dvd_mul_right _ _),lt_of_lt_of_le hl (Nat.le_mul_of_pos_right n hp)⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (ht hj)
      exact ⟨mul_dvd_mul_right hd p, Nat.mul_lt_mul_of_pos_right hl hp⟩
  · rw [sum_union dis, sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h),
        ← sum_mul, he, hf]

private lemma lift {n p u : ℕ} (h : Covers n u) (hp : 0 < p) (fresh : ¬ p ∣ n)
    (wide : 31*p + 31 ≤ u) : Covers (n*p) (u*(p+1)) := by
  have step : ∀ k : ℕ, 31 ≤ k → k ≤ u → Covers (n*p) (u+k*p) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro h31 t lo hi
      by_cases ht : t ≤ u
      · simpa using attach (b := 0) hp fresh (h t lo ht) ⟨∅,by simp,by simp⟩
      · have ht' := attach hp fresh (h (t-31*p) (by omega) (by omega)) (h 31 le_rfl h31)
        rwa [Nat.sub_add_cancel (by omega : 31*p ≤ t)] at ht'
    | succ k hk ih =>
      intro hku t lo hi
      by_cases ht : t ≤ u+k*p
      · exact ih (by omega) t lo ht
      · rw [Nat.succ_mul] at hi
        have ht' := attach hp fresh (h (t-(k+1)*p) (by rw [Nat.succ_mul]; omega)
          (by rw [Nat.succ_mul]; omega)) (h (k+1) (by omega) hku)
        rwa [Nat.sub_add_cancel (by rw [Nat.succ_mul]; omega : (k+1)*p ≤ t)] at ht'
  rw [mul_add,mul_one,add_comm]
  exact step u (by omega) le_rfl

/-- Check an interval of possible first factors of the exceptional product. -/
private def sieve : ℕ → ℕ → Bool
  | 0, p => 471605973097916888082900 % (78089610*p - 686696693760) != 0
  | k+1, p => sieve k p && sieve k (p + 2^k)

private lemma sieve_sound {k l p : ℕ} (ok : sieve k l = true) (lo : l ≤ p) (hi : p < l+2^k) :
    ¬ (78089610*p - 686696693760) ∣ 471605973097916888082900 := by
  induction k generalizing l with
  | zero =>
    have : p = l := by simp at hi; omega
    subst p
    simpa [sieve,Nat.dvd_iff_mod_eq_zero] using ok
  | succ k ih =>
    rw [sieve,Bool.and_eq_true] at ok
    rw [pow_succ] at hi
    rcases lt_or_ge p (l+2^k) with h|h
    · exact ih ok.1 lo h
    · exact ih ok.2 h (by omega)

set_option maxHeartbeats 3000000 in
private lemma no_factor : sieve 14 8794 = true := by decide +kernel

private lemma exceptional {p q : ℕ} (hq : p < q)
    (eq : 686696693760 * (p+1) * (q+1) = 2 * (343387391685*p*q) + 30) : False := by
  have lo : 8794 ≤ p := by
    by_contra! lt
    nlinarith only [Nat.mul_le_mul_right q (show p ≤ 8793 by omega),eq]
  have hi : p < 17589 := by
    by_contra! ge
    nlinarith only [Nat.mul_le_mul_right q ge,eq,hq,ge]
  apply sieve_sound no_factor lo (by norm_num; omega)
  refine ⟨78089610*q - 686696693760, ?_⟩
  have h1 : 686696693760 ≤ 78089610*p := by omega
  have h2 : 686696693760 ≤ 78089610*q := by omega
  have hf := congrArg (fun x => x * (78089610*q - 686696693760)) (Nat.sub_add_cancel h1)
  have hg := congrArg (fun x => x * p) (Nat.sub_add_cancel h2)
  nlinarith only [eq,hf,hg,Nat.sub_add_cancel h2]

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

set_option maxRecDepth 8192 in
private lemma base_sum : sigma 1 343387391685 = 686696693760 := by
  change sigma 1 (3*5*13*19*23*31*43*3023) = _
  rw [append_prime (p := 3023) (by decide +kernel),
      append_prime (p := 43) (by decide),
      append_prime (p := 31) (by decide),
      append_prime (p := 23) (by decide),
      append_prime (p := 19) (by decide),
      append_prime (p := 13) (by decide),
      append_prime (p := 5) (by decide),
      sigma_one_apply 3, Nat.prime_three.divisors] <;> decide

private lemma fresh {p : ℕ} (hp : p.Prime) (h : 3025 ≤ p) : ¬ p ∣ 343387391685 := by
  change ¬ p ∣ 3*5*13*19*23*31*43*3023
  simp only [hp.dvd_mul]
  intro he
  rcases he with ((((((a|a)|a)|a)|a)|a)|a)|a <;> exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) a

private lemma impossible {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlo : 3025 ≤ p)
    (hlt : p < q) (bound : 343387391685*p*q < 10^21)
    (hw : Nat.Weird (343387391685*p*q)) : False := by
  have hpf := fresh hp hlo
  have hqf : ¬ q ∣ 343387391685*p := by
    rw [hq.dvd_mul]
    exact not_or_intro (fresh hq (by omega)) (Nat.not_dvd_of_pos_of_lt hp.pos hlt)
  have qhi : q ≤ 1000000 := by
    nlinarith only [bound,Nat.mul_le_mul_right q hlo]
  have r := lift regular hp.pos hpf (by omega)
  have r' := lift r hq.pos hqf (by omega)
  have total : (∑ i ∈ (343387391685*p*q).properDivisors, i) + 343387391685*p*q =
      686696693760*(p+1)*(q+1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
        append_prime hq hqf,append_prime hp hpf,base_sum]
  have ha := hw.1
  unfold Nat.Abundant at ha
  obtain ⟨t, he⟩ := Nat.exists_eq_add_of_le ha.le
  have eq : 686696693760*(p+1)*(q+1) = 2*(343387391685*p*q) + t := by omega
  have lo : 31 ≤ t := by
    have : t ≠ 30 := fun h => exceptional hlt (by omega)
    have hd : 30 ∣ t := by
      apply (Nat.dvd_add_right (show 30 ∣ 2 * (343387391685*p*q) by
        rw [← mul_assoc,← mul_assoc]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)).mp
      rw [← eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    omega
  have hi : t ≤ 343309302044*(p+1)*(q+1) := by
    nlinarith only [eq,hlo,hlt,Nat.mul_le_mul_right q hlo]
  obtain ⟨s,hs,hsum⟩ := r' t lo hi
  have hd := sum_sdiff hs (f := fun i => i)
  exact hw.2 ⟨Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos,
    (343387391685*p*q).properDivisors \ s, sdiff_subset, by omega⟩

private lemma exponents {p q e f g : ℕ} (hp : 3025 ≤ p) (hq : p < q)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (bound : 113591595 * 3023^e * p^f * q^g < 10^21) : e = 1 ∧ f = 1 ∧ g = 1 := by
  have aux {x k : ℕ} (hx : 3023 ≤ x) (hk : 0 < k) : 3023 ≤ x^k :=
    hx.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < x) hk)
  have top : 113591595 * (3023^2) * 3023 * 3023 < 10^21 → False := by decide
  have hl := aux (x:=3023) le_rfl he
  have hm := aux (x:=p) (by omega) hf
  have hr := aux (x:=q) (by omega) hg
  have lower {x k : ℕ} (hx : 3023 ≤ x) (hk : 2 ≤ k) : 3023^2 ≤ x^k :=
    (Nat.pow_le_pow_left hx 2).trans (Nat.pow_le_pow_right (by omega) hk)
  by_cases h : 2 ≤ e
  · exact False.elim (top (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (lower le_rfl h)) hm) hr) bound))
  by_cases h' : 2 ≤ f
  · have ht := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 113591595 hl) (lower (by omega : 3023 ≤ p) h')) hr) bound
    norm_num at ht
  by_cases h'' : 2 ≤ g
  · have ht := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 113591595 hl) hm) (lower (by omega : 3023 ≤ q) h'')) bound
    norm_num at ht
  omega

end Prefix3023

open Prefix3023 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro xs ys h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨p,f⟩,⟨q,g⟩,rfl⟩ := List.length_eq_two.mp hlen
  simp only [List.foldr, and_true] at hys
  obtain ⟨hp,_,pp,_,hf,hq,_,pq,_,hg⟩ := hys
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨_,rfl,_,ha⟩,⟨⟨b,eb⟩,_,⟨_,rfl,_,hb⟩,⟨⟨c,ec⟩,_,⟨_,rfl,_,hc⟩,
    ⟨⟨d,ed⟩,_,⟨_,rfl,_,hd⟩,⟨⟨i,ei⟩,_,⟨_,rfl,_,hi⟩,⟨⟨j,ej⟩,_,⟨_,rfl,_,hj⟩,
    ⟨⟨k,ek⟩,_,⟨_,rfl,_,hk⟩,⟨⟨l,e⟩,_,⟨_,rfl,he,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 1 = ea := ha trivial
  obtain rfl : 1 = eb := hb trivial
  obtain rfl : 1 = ec := hc trivial
  obtain rfl : 1 = ed := hd trivial
  obtain rfl : 1 = ei := hi trivial
  obtain rfl : 1 = ej := hj trivial
  obtain rfl : 1 = ek := hk trivial
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, pow_one, ← mul_assoc]
  intro bound hw _
  obtain ⟨rfl,rfl,rfl⟩ := exponents (q := q) hp (by omega) he hf hg bound
  simp only [pow_one] at bound hw
  exact impossible pp pq hp (by omega) bound hw

