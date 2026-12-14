import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Credit: @para1lel
/-! Lift the interval of divisor sums from 7371. An estimate on the
    four prime reciprocals in the last deficient prefix bounds the
    product of the five primes. The remaining small excesses are 2, 6
    and 18. Check the prefix by a list recursion, stopping at each
    level by abundance and size, and the last prime by division. -/
namespace Five31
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

private lemma seed : Span 19 7371 := by
  let ds : List ℕ := [1,3,7,9,13,21,27,39]
  have cert : ∀ t : Fin 102, 19 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 7371 ∧ i ≤ 39 := by decide
  apply extend (ds := [63,81,91,117,189,273,351,567,819,1053,2457]) (b := 39) (u := 101) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma low {B y : ℕ} (dv : 7371 ∣ B) (hy : y < 19) :
    ∃ k ≤ 2, k ≤ y ∧ Rep B (y-k) := by
  let ds : List ℕ := [1,3,7,9,13]
  have cert : ∀ y : Fin 19, ∃ k : Fin 3, k.val ≤ y.val ∧ reachable ds (y.val-k.val) = true := by
    decide +kernel
  obtain ⟨k,he,hr⟩ := cert ⟨y,hy⟩
  have sound : ∀ i ∈ ds, i ∣ 7371 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨k.val,by omega,he,s,fun i hi => (sound i (hs i hi)).trans dv,h⟩

private lemma digit (t : ℕ) : ∃ d ≤ 31, d%13 = t%13 ∧ Rep 567 d := by
  let ds : List ℕ := [1,3,7,9,21,27]
  have cert : ∀ i : Fin 13, ∃ v : Fin 32, v.val%13 = i.val ∧ reachable ds v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%13,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 567 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

private lemma repeat_power {L n m p : ℕ} (seed : Span L m) (hp : 0 < p)
    (fresh : ¬p ∣ n) (div : n ∣ m) (wide : 5*(L*p+31) ≤ 4*m)
    (digit : ∀ t, ∃ d ≤ 31, d%p = t%p ∧ Rep n d) (i : ℕ) : Span L (m*p^i) := by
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

private lemma grow {B p : ℕ} (seed : Span 19 B) (dv : 7371 ∣ B) (hp : 0 < p) (fresh : ¬p ∣ B)
    (wide : 5*(3*p+19) ≤ 4*B) (i : ℕ) : Span 19 (B*p^i) := by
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
    obtain ⟨k,hk,hq,h⟩ : ∃ k ≤ 2, k ≤ (t-19)/p ∧ Rep (B*p^i) ((t-19)/p-k) := by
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

private lemma final_digit {F t o K : ℕ} (seed : Span 19 F) (dv : 7371 ∣ F) (large : 2000 ≤ F)
    (_hk : 2 ≤ K) (two : K ∣ 2*F) (multiple : K ∣ sigma 1 F) (tp : t.Prime) (fresh : ¬t ∣ F) (ht : 31 ≤ t) (ho : 0 < o)
    (room : 14 ≤ K ∨ 5*(3*t+19) ≤ 4*F)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 → x ≠ 4 → x ≠ 8 → x ≠ 10 → x ≠ 16 →
      2*(F*t^o)+x = sigma 1 F*weight t o → False)
    (hw : Nat.Weird (F*t^o)) (prim : ∀ d ∈ (F*t^o).properDivisors, d.Deficient) : False := by
  have pos := Nat.mul_pos (show 0 < F by omega) (pow_pos tp.pos o)
  have dep := proper_bound pos prim (show 0 < F by omega)
    (tp.one_lt.trans_le (Nat.le_self_pow ho.ne' t)) (dvd_refl _)
  have gap : sigma 1 F + K ≤ 2*F := by
    have gd : K ∣ 2*F-sigma 1 F := Nat.dvd_sub two multiple
    have ge := Nat.le_of_dvd (Nat.sub_pos_of_lt dep) gd
    omega
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le h.le
  have sig := sigma_step tp fresh o
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,he] at sig
  have eq : 2*F*t^o+x = sigma 1 F*weight t o := by rw [mul_assoc]; omega
  have ab : 2*F*t^o < sigma 1 F*weight t o := by rw [mul_assoc]; omega
  have frac : (2*F*t^o+x)*(t-1) ≤ sigma 1 F*(t*t^o) := by
    rw [eq,mul_assoc]
    exact Nat.mul_le_mul_left _ (single_ratio tp.pos le_rfl)
  have aux (gap : sigma 1 F + 14 ≤ 2*F) : 5*(3*t+19) ≤ 4*F := by
    have h : 2*F*(t-1) < sigma 1 F*t := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le (t^o))
      rw [mul_right_comm,mul_assoc (sigma 1 F)]
      exact (Nat.mul_lt_mul_of_pos_right ab (by omega : 0 < t-1)).trans_le (by rwa [eq] at frac)
    rw [Nat.mul_sub,mul_one] at h
    have h' := Nat.mul_le_mul_right t gap
    rw [add_mul] at h'
    omega
  have carry := room.elim (fun _ => aux (by omega)) id
  have cap : 5*x ≤ 4*(F*t^o) := by
    have hi := frac.trans (Nat.mul_le_mul_right _ dep.le)
    rw [add_mul,mul_right_comm (2*F),← mul_assoc (2*F) t] at hi
    have div : 5 ≤ t-1 := by omega
    have le := Nat.mul_le_mul_left x div
    rw [Nat.mul_sub,mul_one,Nat.sub_mul] at hi
    rw [mul_assoc 2 F (t^o)] at hi
    clear * - hi le
    omega
  have g : K ∣ x := (Nat.dvd_add_right (dvd_mul_of_dvd_left two (t^o))).mp
    (eq.symm ▸ dvd_mul_of_dvd_left multiple (weight t o))
  by_cases hx : 19 ≤ x
  · exact contradict_weird hw pos he (by omega) (grow seed dv tp.pos fresh carry o x hx cap)
  have lift : 7371 ∣ F*t^o := dvd_mul_of_dvd_left dv _
  by_cases h₁ : x = 12
  · apply contradict_weird hw pos he (by omega)
    rw [h₁]
    exact enlarge ⟨{3,9},by decide,by decide⟩ lift
  by_cases h₂ : x = 14
  · apply contradict_weird hw pos he (by omega)
    rw [h₂]
    exact enlarge ⟨{1,13},by decide,by decide⟩ lift
  by_cases n4 : x = 4
  · apply contradict_weird hw pos he (by omega)
    rw [n4]
    exact enlarge ⟨{1,3},by decide,by decide⟩ lift
  by_cases n8 : x = 8
  · apply contradict_weird hw pos he (by omega)
    rw [n8]
    exact enlarge ⟨{1,7},by decide,by decide⟩ lift
  by_cases n10 : x = 10
  · apply contradict_weird hw pos he (by omega)
    rw [n10]
    exact enlarge ⟨{3,7},by decide,by decide⟩ lift
  by_cases n16 : x = 16
  · apply contradict_weird hw pos he (by omega)
    rw [n16]
    exact enlarge ⟨{7,9},by decide,by decide⟩ lift
  exact exclude x (by omega) (by omega) g h₁ h₂ n4 n8 n10 n16 (by rw [← mul_assoc]; exact eq)

private lemma regular {F q r s t k l m o K : ℕ} (seed : Span 19 F) (dv : 7371 ∣ F)
    (large : 6300000 ≤ F) (hk₀ : 2 ≤ K) (two : K ∣ 2*F) (multiple : K ∣ sigma 1 F)
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (fq : ¬q ∣ F) (fr : ¬r ∣ F) (fs : ¬s ∣ F) (ft : ¬t ∣ F)
    (hq : 43 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (room : 14 ≤ K ∨ 43 ≤ q)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 → x ≠ 4 → x ≠ 8 → x ≠ 10 → x ≠ 16 →
       sigma 1 F*weight q k*weight r l*weight s m*weight t o =
       2*(F*q^k*r^l*s^m*t^o)+x → False)
    (size : F*q^k*r^l*s^m*t^o < 10^21) (hw : Nat.Weird (F*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (F*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have u : s < 500000 := by
    by_contra! hs
    have z := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul large
      (hq.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 45 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      (hs.trans (Nat.le_self_pow hm.ne' _))) ((by omega : 500000 ≤ t).trans (Nat.le_self_pow ho.ne' _))) size
    norm_num at z
  have fq' : ¬ r ∣ F*q^k := prime_step rp fr qp.pos (by omega)
  have fs' : ¬ s ∣ F*q^k*r^l := prime_step sp (prime_step sp fs qp.pos (by omega)) rp.pos (by omega)
  have ft' : ¬ t ∣ F*q^k*r^l*s^m := prime_step tp
    (prime_step tp (prime_step tp ft qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have d₁ := dvd_mul_of_dvd_left dv (q^k)
  have d₂ := dvd_mul_of_dvd_left d₁ (r^l)
  have d₃ := dvd_mul_of_dvd_left d₂ (s^m)
  have a := Nat.le_mul_of_pos_right F (pow_pos qp.pos k)
  have b := Nat.le_mul_of_pos_right (F*q^k) (pow_pos rp.pos l)
  have c := Nat.le_mul_of_pos_right (F*q^k*r^l) (pow_pos sp.pos m)
  have wq := grow seed dv qp.pos fq (by omega) k
  have wr := grow wq d₁ rp.pos fq' (by omega) l
  have ws := grow wr d₂ sp.pos fs' (by omega) m
  refine final_digit ws d₃ (by omega) hk₀ ?_ ?_ tp ft' (by omega) ho ?_ ?_ hw prim
  · rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left two _) _) _
  · rw [sigma_step sp fs',sigma_step rp fq',sigma_step qp fq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left multiple _) _) _
  · rcases room with h|h
    · exact Or.inl h
    right
    have lo := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul large
      (h.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 45 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      ((by omega : 47 ≤ s).trans (Nat.le_self_pow hm.ne' _))
    have u := lt_of_le_of_lt (Nat.mul_le_mul lo (Nat.le_self_pow ho.ne' _)) size
    omega
  · rw [sigma_step sp fs',sigma_step rp fq',sigma_step qp fq]
    exact fun x b c d e f j k l m h => exclude x b c d e f j k l m h.symm

private lemma start {i : ℕ} (hi : 1 ≤ i) : Span 19 (567*13^i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,pow_one,← mul_assoc]
  exact repeat_power seed (by decide) (by decide) (by decide) (by decide) digit _

private lemma sigBase {f i j p u : ℕ} (pp : p.Prime) (hp : 41 ≤ p) :
    sigma 1 (81*7^f*13^i*31^j*p^u) = 121*weight 7 f*weight 13 i*weight 31 j*weight p u := by
  have free {d : ℕ} (dp : d.Prime) (dh : 7 ≤ d) : ¬ d ∣ 81 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (dp.dvd_of_dvd_pow (show d ∣ 3^4 from h))
  have fp : ¬p ∣ 81*7^f*13^i*31^j := prime_step pp (prime_step pp
    (prime_step pp (free pp (by omega)) (by decide) (by omega)) (by decide) (by omega)) (by decide) (by omega)
  have f31 : ¬31 ∣ 81*7^f*13^i := prime_step (by decide : Nat.Prime 31)
    (prime_step (by decide : Nat.Prime 31) (by decide : ¬31 ∣ 81) (by decide) (by decide)) (by decide) (by decide)
  have f13 : ¬13 ∣ 81*7^f := prime_step (by decide : Nat.Prime 13) (by decide) (by decide) (by decide)
  have sg : sigma 1 81 = 121 := by
    rw [show 81 = 3^4 by decide,sigma_one_apply_prime_pow Nat.prime_three]
    decide
  rw [sigma_step pp fp,sigma_step (by decide : Nat.Prime 31) f31,
    sigma_step (by decide : Nat.Prime 13) f13,sigma_step (by decide : Nat.Prime 7) (by decide),sg]

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

private lemma amgm2 (a b : ℕ) : 4*a*b ≤ (a+b)^2 := by
  have aux (x y : ℕ) (h : y ≤ x) : 4*x*y ≤ (x+y)^2 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (y+z+y)^2 = 4*(y+z)*y+z^2 by ring]
    omega
  rcases le_total a b with h | h
  · simpa only [mul_assoc,mul_comm,mul_left_comm,add_comm] using aux b a h
  exact aux a b h

private lemma amgm4 (a b c d : ℕ) : 4^4*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  calc
    _ = 4^2*((4*a*b)*(4*c*d)) := by ring
    _ ≤ 4^2*((a+b)^2*(c+d)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (amgm2 _ _) (amgm2 _ _))
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (amgm2 _ _) _
    _ = _ := by ring

private lemma product_bound {p q r s B S L : ℕ}
    (hd : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*B*p*q*r*s)
    (coef : (2*B-S)*L ≤ 4*S) (pos : 0 < p*q*r*s) :
    L^4 ≤ p*q*r*s := by
  let A := p*q*r+p*q*s+p*r*s+q*r*s
  let U := p*q*r*s
  have h : S*A < (2*B-S)*U := by
    have h₁ : S*(U+A) ≤ S*(p+1)*(q+1)*(r+1)*(s+1) := by
      rw [show S*(p+1)*(q+1)*(r+1)*(s+1) =
        S*((U+A)+(p*q+p*r+p*s+q*r+q*s+r*s+p+q+r+s+1)) by unfold U A; ring]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    have h₂ := h₁.trans_lt hd
    rw [mul_add] at h₂
    rw [Nat.sub_mul]
    have hu : 2*B*U = 2*B*p*q*r*s := by simp only [U,mul_assoc]
    omega
  have ha : 4^4*U^3 ≤ A^4 := by
    simpa only [pow_succ,pow_zero,mul_one,mul_assoc,mul_left_comm,mul_comm,U,A]
      using amgm4 (p*q*r) (p*q*s) (p*r*s) (q*r*s)
  have vd : 0 < 2*B-S := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) h)
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos vd 4) (pow_pos pos 3))
  calc
    _ = ((2*B-S)*L)^4 * U^3 := by unfold U; ring
    _ ≤ (4*S)^4 * U^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left coef _)
    _ = S^4 * (4^4*U^3) := by ring
    _ ≤ S^4 * A^4 := Nat.mul_le_mul_left _ ha
    _ = (S*A)^4 := by ring
    _ ≤ ((2*B-S)*U)^4 := Nat.pow_le_pow_left h.le _
    _ = _ := by unfold U; ring

private lemma prefix3 {n a b c d f i j u p : ℕ} (pp : p.Prime)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hp : 41 ≤ p) (ha : p < a) (ab : a < b) (bc : b < c) (cd : c < d)
    (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (dv : 81*7^f*13^i*31^j*p^u*a*b*c*d ∣ n) :
    121*weight 7 f*weight 13 i*weight 31 j*weight p u*(a+1)*(b+1)*(c+1) <
      162*7^f*13^i*31^j*p^u*a*b*c := by
  let F := 81*7^f*13^i*31^j*p^u
  have free {d : ℕ} (dp : d.Prime) (dh : p < d) : ¬d ∣ F := by
    have hn : ¬ d ∣ 81 := fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3)
      (by omega) (dp.dvd_of_dvd_pow (show d ∣ 3^4 from h))
    exact prime_step dp (prime_step dp (prime_step dp (prime_step dp hn (by decide) (by omega))
      (by decide) (by omega)) (by decide) (by omega)) pp.pos dh
  have p0 := pp.pos
  have fp : 0 < F := by unfold F; positivity
  have fb : ¬ b ∣ F*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (free pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have fc : ¬ c ∣ F*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro (free pc (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc))) (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  have sub := proper_bound pos primitive
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos fp pa.pos) pb.pos) pc.pos) (show 1 < d by omega) dv
  rw [append_prime pc fc,append_prime pb fb,append_prime pa (free pa ha)] at sub
  unfold F at sub
  rw [sigBase pp hp] at sub
  simpa only [← mul_assoc,show 2*81 = 162 by decide] using sub

private lemma smallDigit (t : ℕ) : ∃ d ≤ 31, d%7 = t%7 ∧ Rep 81 d := by
  let ds : List ℕ := [1,3,9]
  have cert : ∀ i : Fin 7, ∃ v : Fin 32, v.val%7 = i.val ∧ reachable ds v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%7,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 81 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

set_option maxHeartbeats 1000000 in
private lemma general {f i j u p q r s t k l m o K : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 41 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (wide : 2 ≤ K) (two : K ∣ 2*(81*7^f*13^i*31^j))
    (multiple : K ∣ 121*weight 7 f*weight 13 i*weight 31 j)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 → x ≠ 4 → x ≠ 8 → x ≠ 10 → x ≠ 16 →
      121*weight 7 f*weight 13 i*weight 31 j*weight p u*weight q k*weight r l*weight s m*weight t o =
       2*(81*7^f*13^i*31^j*p^u*q^k*r^l*s^m*t^o)+x → False)
    (size : 81*7^f*13^i*31^j*p^u*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (81*7^f*13^i*31^j*p^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (81*7^f*13^i*31^j*p^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have initial : Span 19 (81*7^f*13^i) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 1 ≤ f by omega)
    have base := start hi
    have h := repeat_power base (by decide : 0 < 7) (by decide : ¬7 ∣ 81)
      (dvd_mul_of_dvd_left (by decide : 81 ∣ 567) _) (by
        have z := Nat.mul_le_mul_left 567 (Nat.le_self_pow (show 0 < i from hi).ne' 13)
        omega) smallDigit a
    rw [ha,pow_add,pow_one,← mul_assoc,mul_right_comm (81*7)]
    exact h
  have d₁ : 7371 ∣ 81*7^f*13^i := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (dvd_refl 81) (Nat.pow_dvd_pow 7 (show 1 ≤ f by omega))) (Nat.pow_dvd_pow 13 hi)
  have d₂ := dvd_mul_of_dvd_left d₁ (31^j)
  have d₃ := dvd_mul_of_dvd_left d₂ (p^u)
  have lo := Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.le_self_pow (show 0 < f by omega).ne' 7))
    (Nat.le_self_pow (show 0 < i from hi).ne' 13)
  have mid := Nat.mul_le_mul lo (Nat.le_self_pow (show 0 < j from hj).ne' 31)
  have large := Nat.mul_le_mul mid (hp.trans (Nat.le_self_pow hu.ne' p))
  have pu : p < 10000 := by
    by_contra! h
    have z := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul mid (h.trans (Nat.le_self_pow hu.ne' p)))
      ((by omega : 10000 ≤ q).trans (Nat.le_self_pow hk.ne' q)))
      ((by omega : 10000 ≤ r).trans (Nat.le_self_pow hl.ne' r)))
      ((by omega : 10000 ≤ s).trans (Nat.le_self_pow hm.ne' s)))
      ((by omega : 10000 ≤ t).trans (Nat.le_self_pow ho.ne' t))) size
    norm_num at z
  have free {p : ℕ} (pp : p.Prime) (hp : 31 ≤ p) : ¬p ∣ 81*7^f*13^i := by
    apply prime_step pp _ (by decide) (by omega)
    apply prime_step pp _ (by decide) (by omega)
    exact fun he => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega)
      (pp.dvd_of_dvd_pow (show p ∣ 3^4 from he))
  have f31 := free (by decide : Nat.Prime 31) le_rfl
  have fp : ¬p ∣ 81*7^f*13^i*31^j := prime_step pp (free pp (by omega)) (by decide) (by omega)
  have next {b : ℕ} (bp : b.Prime) (hb : p < b) : ¬b ∣ 81*7^f*13^i*31^j*p^u :=
    prime_step bp (prime_step bp (free bp (by omega)) (by decide) (by omega)) pp.pos hb
  have w₁ := grow initial d₁ (by decide) f31 (by omega) j
  have w₂ := grow w₁ d₂ pp.pos fp (by omega) u
  have eq := sigBase (f := f) (i := i) (j := j) (u := u) pp (by omega)
  refine regular w₂ d₃ (by omega) (by omega : 2 ≤ K) (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left two _)
    (by rw [eq]; exact dvd_mul_of_dvd_left multiple _) qp rp sp tp
    (next qp (by omega)) (next rp (by omega)) (next sp (by omega)) (next tp (by omega))
    (by omega) qr rs st hk hl hm ho (Or.inr (by omega)) ?_ size hw prim
  rw [eq]
  exact exclude

private lemma volume {p q r s t B S L : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hd : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*B*p*q*r*s)
    (coef : (2*B-S)*L ≤ 4*S) : L^4 ≤ p*q*r*s ∧ L^5 ≤ p*q*r*s*t := by
  have bound := product_bound hd coef (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pp.pos qp.pos) rp.pos) sp.pos)
  have lt : L ≤ t := by
    by_contra! ht
    have small : p*q*r*s ≤ t^4 := by
      simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (by omega : p ≤ t) (by omega : q ≤ t)) (by omega : r ≤ t)) (by omega : s ≤ t)
    exact (Nat.pow_lt_pow_left ht (by decide : 4 ≠ 0)).not_ge (bound.trans small)
  exact ⟨bound,by rw [pow_succ]; exact Nat.mul_le_mul bound lt⟩

private lemma forbid {p q r s t B S L : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hd : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*B*p*q*r*s)
    (size : B*p*q*r*s*t < 10^21)
    (coef : (2*B-S)*L ≤ 4*S) (limit : 10^21 ≤ B*L^5) : False := by
  have z := limit.trans (Nat.mul_le_mul_left B (volume pp qp rp sp pq qr rs st hd coef).2)
  exact size.not_ge (by simpa only [← mul_assoc] using z)

private lemma count {a b c d w i j k l u F L Q : ℕ} (pos : 0 < Q) (limit : 10^21 ≤ F*L^5*Q^4)
    (ha : Q ≤ a) (ab : a < b) (bc : b < c) (cd : c < d) (dw : d < w)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hu : 0 < u)
    (vol : L^5 ≤ a*b*c*d*w) (bound : F*a^i*b^j*c^k*d^l*w^u < 10^21) :
    i ≤ 4 ∧ j ≤ 4 ∧ k ≤ 4 ∧ l ≤ 4 ∧ u ≤ 4 := by
  have base {p e : ℕ} (hp : Q ≤ p) (he : 0 < e) : p*Q^(e-1) ≤ p^e := by
    have h := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp (e-1))
    rwa [← pow_succ',Nat.sub_add_cancel he] at h
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left F (base ha hi)) (base (by omega : Q ≤ b) hj))
    (base (by omega : Q ≤ c) hk)) (base (by omega : Q ≤ d) hl)) (base (by omega : Q ≤ w) hu)) bound
  have eq : F*(a*Q^(i-1))*(b*Q^(j-1))*(c*Q^(k-1))*(d*Q^(l-1))*(w*Q^(u-1)) =
      F*(a*b*c*d*w)*Q^((i-1)+(j-1)+(k-1)+(l-1)+(u-1)) := by
    simp only [pow_add]
    ring
  rw [eq] at h
  by_contra! hnot
  have hlower : 4 ≤ (i-1)+(j-1)+(k-1)+(l-1)+(u-1) := by omega
  have h' := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left F vol)
    (Nat.pow_le_pow_right pos hlower)) h
  exact limit.not_gt (by simpa using h')


private lemma positive (p i : ℕ) : 0 < weight p i := by
  induction i with
  | zero => simp [weight]
  | succ i ih => rw [weight]; omega

private lemma larger {p i : ℕ} (hi : 0 < i) : p^i < weight p i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [weight]
  exact Nat.lt_add_of_pos_left (positive p i)

private def last (T M : ℕ) : Bool :=
  decide (M ≤ T) ||
    (T%(M-T) != 2%(M-T) && T%(M-T) != 6%(M-T) && T%(M-T) != 18%(M-T) &&
     let u := T/(M-T)+1
     decide (2*10^21 ≤ M*u^2) || (List.range' 2 3).all fun i =>
       let a := T*weight u i
       let b := M*u^i
       a != b+2 && a != b+6 && a != b+18)

private lemma terminal {T M u i x : ℕ} (hx : x = 2 ∨ x = 6 ∨ x = 18)
    (hh : 18 < T) (hu : 0 < u) (hi : 0 < i) (ui : i ≤ 4)
    (size : M*u^i < 2*10^21) (eq : T*weight u i = M*u^i+x) (chk : last T M = true) : False := by
  have hle : T < M := by
    by_contra! bad
    have h := Nat.mul_le_mul_right (u^i) bad
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [weight,mul_add] at eq
    simp only [Nat.succ_eq_add_one] at eq h
    have := Nat.le_mul_of_pos_right T (positive u j)
    omega
  simp only [last,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true] at chk
  obtain ⟨⟨⟨a₂,a⟩,b⟩,d⟩ := chk.resolve_left hle.not_ge
  by_cases simple : i = 1
  · subst i
    simp [weight,mul_add] at eq
    have he : T = (M-T)*u+x := by rw [Nat.sub_mul]; omega
    have hr : T%(M-T) = x%(M-T) := by
      conv_lhs => lhs; rw [he]
      rw [Nat.mul_add_mod_self_left]
    rcases hx with rfl|rfl|rfl
    · exact a₂ hr
    · exact a hr
    · exact b hr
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
  have mem : i ∈ List.range' 2 3 := by simp; omega
  obtain ⟨⟨a₂',a'⟩,b'⟩ := d.resolve_left sz.not_ge i mem
  rcases hx with rfl|rfl|rfl
  · exact a₂' eq
  · exact a' eq
  · exact b' eq

private def viable (T : ℕ) : Bool := T%27 != 0 && T%7 != 0 && T%13 != 0 && T%31 != 0

set_option maxRecDepth 18000 in
private def primes : List ℕ :=
  [41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,
   109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,
   197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,
   283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,
   389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,
   487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,
   599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,
   691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,
   811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,
   919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,
   1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,
   1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,
   1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,
   1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,
   1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,
   1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1681,1693,1697,1699,1709,
   1721,1723,1733,1741,1747,1753,1759,1763,1777,1783,1787,1789,1801,1811,1823,1831,
   1847,1849,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1927,1931,1933,1949,
   1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2021,2027,2029,2039,2053,2063,
   2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2173,
   2179,2203,2207,2209,2213,2221,2237,2239,2243,2251,2267,2269,2273,2279,2281,2287,
   2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,
   2399,2411,2417,2419,2423,2437,2441,2447,2459,2467,2473,2477,2491,2501,2503,2521,
   2531,2537,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2623,2633,2647,
   2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,
   2741,2747,2749,2753,2767,2773,2777,2789,2791,2797,2801,2803,2809,2819,2833,2837,
   2843,2851,2857,2861,2867,2879,2881,2887,2897,2903,2909,2911,2917,2927,2939,2953,
   2957,2963,2969,2971,2993,2999,3001,3011,3019,3023,3037,3041,3049,3053,3061,3067,
   3079,3083,3089,3109,3119,3121,3127,3137,3139,3149,3163,3167,3169,3181,3187,3191,
   3203,3209,3217,3221,3229,3233,3239,3251,3253,3257,3259,3271,3299,3301,3307,3313,
   3319,3323,3329,3331,3337,3343,3347,3359,3361,3371,3373,3389,3391,3397,3403,3407,
   3413,3431,3433,3449,3457,3461,3463,3467,3469,3481,3491,3499,3511,3517,3527,3529,
   3533,3539,3541,3547,3551,3557,3559,3569,3571,3581,3583,3593,3599,3607,3613,3617,
   3623,3631,3637,3643,3649,3659,3671,3673,3677,3691,3697,3701,3709,3713,3719,3721,
   3727,3733,3739,3761,3763,3767,3769,3779,3793,3797,3803,3821,3823,3827,3833,3847,
   3851,3853,3863,3869,3877,3881,3889,3901,3907,3911,3917,3919,3923,3929,3931,3943,
   3947,3953,3967,3977,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,
   4079,4087,4091,4093,4099,4111,4127,4129,4133,4139,4141,4153,4157,4159,4171,4177,
   4183,4187,4189,4201,4211,4217,4219,4223,4229,4231,4241,4243,4253,4259,4261,4271,
   4273,4283,4289,4297,4307,4327,4331,4337,4339,4343,4349,4357,4363,4373,4387,4391,
   4397,4399,4409,4421,4423,4429,4441,4447,4451,4453,4457,4463,4469,4481,4483,4489,
   4493,4507,4513,4517,4519,4523,4547,4549,4559,4561,4567,4583,4591,4597,4601,4603,
   4621,4633,4637,4639,4643,4649,4651,4657,4661,4663,4673,4679,4687,4691,4703,4717,
   4721,4723,4729,4733,4747,4751,4757,4759,4783,4787,4789,4793,4799,4801,4813,4817,
   4819,4831,4841,4859,4861,4871,4877,4889,4891,4897,4903,4909,4919,4931,4933,4937,
   4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5029,5039,
   5041,5051,5059,5063,5077,5081,5087,5099,5101,5107,5113,5119,5123,5141,5147,5153,
   5167,5171,5179,5183,5189,5197,5207,5209,5227,5231,5233,5237,5251,5261,5273,5279,
   5281,5293,5297,5303,5309,5311,5323,5329,5333,5347,5351,5353,5371,5381,5387,5393,
   5399,5407,5413,5417,5419,5429,5431,5437,5441,5443,5449,5459,5461,5471,5477,5479,
   5483,5501,5503,5507,5519,5521,5527,5531,5557,5561,5563,5569,5573,5581,5591,5609,
   5617,5623,5633,5639,5641,5647,5651,5653,5657,5659,5669,5671,5683,5689,5693,5699,
   5701,5711,5717,5723,5737,5741,5743,5749,5767,5777,5779,5783,5791,5801,5807,5813,
   5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5891,5893,5897,5903,
   5917,5923,5927,5939,5953,5959,5963,5969,5977,5981,5987,5989,6007,6011,6029,6037,
   6043,6047,6053,6059,6067,6073,6077,6079,6089,6091,6101,6109,6113,6121,6131,6133,
   6143,6151,6157,6161,6163,6173,6191,6197,6199,6203,6211,6217,6221,6229,6241,6247,
   6257,6263,6269,6271,6277,6283,6287,6299,6301,6311,6313,6317,6319,6323,6329,6337,
   6343,6353,6359,6361,6367,6373,6379,6389,6397,6407,6421,6427,6431,6437,6439,6449,
   6451,6469,6473,6481,6491,6493,6497,6499,6521,6527,6529,6533,6547,6551,6553,6557,
   6563,6569,6571,6577,6581,6599,6607,6619,6637,6649,6653,6659,6661,6667,6673,6679,
   6683,6689,6691,6701,6703,6709,6719,6731,6733,6737,6751,6761,6763,6767,6779,6781,
   6791,6793,6803,6823,6827,6829,6833,6841,6847,6857,6863,6869,6871,6883,6887,6889,
   6893,6899,6901,6907,6911,6917,6943,6947,6949,6959,6961,6967,6971,6977,6983,6991,
   6997,7001,7003,7009,7013,7019,7027,7031,7039,7043,7057,7069,7079,7081,7093,7097,
   7103,7109,7121,7127,7129,7151,7159,7169,7171,7177,7181,7187,7193,7207,7211,7213,
   7219,7229,7237,7243,7247,7253,7261,7283,7297,7303,7307,7309,7313,7321,7331,7333,
   7339,7349,7351,7367,7369,7373,7379,7387,7393,7411,7417,7421,7433,7439,7451,7457,
   7459,7477,7481,7487,7489,7493,7499,7507,7517,7519,7523,7529,7537,7541,7547,7549,
   7559,7561,7571,7573,7577,7583,7589,7591,7597,7603,7607,7621,7639,7643,7649,7661,
   7663,7669,7673,7681,7687,7691,7697,7699,7703,7717,7723,7727,7729,7739,7741,7747,
   7753,7757,7759,7783,7789,7793,7811,7817,7823,7829,7831,7841,7849,7853,7867,7873,
   7877,7879,7883,7897,7901,7907,7913,7919,7921,7927,7933,7937,7949,7951,7957,7963,
   7979,7991,7993,8003,8009,8011,8017,8023,8039,8051,8053,8059,8069,8077,8081,8083,
   8087,8089,8093,8101,8111,8117,8123,8131,8137,8147,8159,8161,8167,8171,8179,8191,
   8201,8209,8213,8219,8221,8231,8233,8237,8243,8249,8263,8269,8273,8287,8291,8293,
   8297,8299,8311,8317,8321,8329,8353,8357,8363,8369,8377,8383,8387,8389,8413,8419,
   8423,8429,8431,8443,8447,8453,8461,8467,8471,8479,8501,8507,8509,8513,8521,8527,
   8537,8539,8543,8549,8557,8563,8573,8581,8597,8599,8609,8611,8623,8627,8629,8633,
   8639,8641,8647,8651,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,
   8741,8747,8753,8761,8777,8779,8783,8791,8803,8807,8819,8821,8831,8837,8839,8849,
   8851,8861,8863,8867,8881,8887,8893,8909,8923,8927,8929,8933,8941,8951,8963,8969,
   8971,8977,8989,8999,9001,9007,9011,9013,9017,9029,9041,9043,9047,9049,9059,9067,
   9071,9073,9089,9091,9103,9109,9127,9133,9137,9143,9151,9157,9161,9167,9169,9173,
   9179,9181,9187,9199,9203,9209,9211,9221,9227,9239,9241,9257,9259,9263,9271,9277,
   9281,9283,9293,9301,9307,9311,9313,9319,9323,9337,9341,9343,9349,9353,9371,9377,
   9379,9389,9391,9397,9403,9409,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,
   9473,9479,9487,9491,9497,9511,9521,9523,9533,9539,9547,9551,9553,9563,9577,9587,
   9589,9593,9601,9613,9617,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,
   9701,9719,9721,9727,9733,9739,9743,9749,9761,9767,9769,9781,9787,9791,9797,9799,
   9803,9811,9817,9829,9833,9839,9847,9851,9853,9857,9859,9869,9871,9881,9883,9887,
   9901,9907,9917,9923,9929,9931,9941,9943,9949,9967,9973,9983,9991,10001,10007,10009,
   10019,10033,10037,10039,10057,10061,10067,10069,10079,10091,10093,10099,10103,10111,10117,10123,
   10133,10139,10141,10147,10151,10159,10163,10169,10177,10181,10187,10193,10201,10207,10211,10223,
   10229,10243,10247,10253,10259,10267,10271,10273,10277,10289,10291,10301,10303,10313,10321,10331,
   10333,10337,10343,10349,10357,10363,10369,10379,10391,10399,10403,10427,10429,10433,10441,10453,
   10457,10459,10463,10477,10481,10487,10499,10501,10513,10519,10529,10531,10537,10541,10547,10553,
   10559,10561,10567,10573,10579,10589,10597,10601,10607,10609,10613,10627,10631,10639,10651,10657,
   10663,10667,10669,10679,10687,10691,10709,10711,10721,10723,10729,10733,10739,10753,10763,10771,
   10781,10783,10789,10793,10799,10807,10823,10831,10837,10847,10853,10859,10861,10867,10873,10877,
   10883,10889,10891,10903,10909,10919,10921,10937,10939,10949,10951,10957,10961,10973,10979,10981,
   10987,10993,11003,11009,11021,11023,11027,11029,11041,11047,11051,11057,11059,11069,11071,11083,
   11087,11093,11111,11113,11117,11119,11131,11147,11149,11159,11161,11171,11173,11177,11183,11189,
   11197,11213,11227,11233,11239,11243,11251,11257,11261,11269,11273,11279,11287,11299,11303,11309,
   11311,11317,11321,11327,11329,11351,11353,11357,11369,11371,11383,11387,11393,11399,11411,11413,
   11423,11437,11443,11447,11449,11461,11467,11471,11483,11489,11491,11497,11503,11519,11521,11527,
   11537,11549,11551,11567,11573,11579,11587,11591,11593,11597,11603,11617,11621,11623,11633,11639,
   11651,11653,11657,11659,11663,11677,11681,11689,11699,11701,11717,11719,11731,11741,11743,11771,
   11773,11777,11779,11783,11789,11797,11801,11807,11813,11819,11821,11827,11831,11833,11839,11857,
   11863,11867,11881,11887,11897,11899,11903,11909,11911,11923,11927,11929,11933,11939,11941,11953,
   11959,11969,11971,11981,11987,11993]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private lemma prime_list : primes =
    (List.range' 41 5980 2).filter (fun p => p.gcd (Nat.factorial 40) == 1) := by decide +kernel

private def stop (k T M a : ℕ) : Bool :=
  decide (2*10^21 ≤ M*a^k ∨ T*a^k ≤ M*(a-1)^k)

private def visit (k v T M : ℕ) (key : ℕ → Bool) (f : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => stop k T M 12001
  | p::ps => stop k T M p || ((!key p || decide (p < v+2 ∨ M*p ≤ T*(p+1)) ||
      if k = 2 ∧ 2*10^21 ≤ M*p*p*p then last (T*(p+1)) (M*p) else
      (List.range' 1 4).all (fun i =>
        decide (2*10^21 ≤ M*p^i*p^(k-1)) || !viable (T*weight p i) || f p i)) && visit k v T M key f ps)

private def pass (d b k v p : ℕ) :=
  if k = 3 then decide ((v*37+p)%d = b/8)
  else if k = 2 then decide ((p/2)%8 = b%8)
  else true

private def walk (d b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, T, M => last T M
  | k+1, v, T, M => decide (M ≤ T ∨ 2*10^21 ≤ M*(T/(M-T)+1)^(k+2)) ||
      visit (k+2) v T M (pass d b (k+1) v) (fun p i => walk d b k p (T*weight p i) (M*p^i)) primes

private lemma viable_of_dvd {T W M x : ℕ} (hx : x = 2 ∨ x = 6 ∨ x = 18)
    (eq : W = M+x) (m27 : 27 ∣ M) (m7 : 7 ∣ M) (m13 : 13 ∣ M) (m31 : 31 ∣ M)
    (div : T ∣ W) : viable T = true := by
  simp only [viable,Bool.and_eq_true,bne_iff_ne]
  have avoid {p : ℕ} (d : p ∣ M) (n : ¬p ∣ x) (h : T%p = 0) : False := by
    have w := dvd_trans (Nat.dvd_of_mod_eq_zero h) div
    rw [eq] at w
    exact n ((Nat.dvd_add_right d).mp w)
  refine ⟨⟨⟨avoid m27 ?_, avoid m7 ?_⟩, avoid m13 ?_⟩, avoid m31 ?_⟩ <;>
    rcases hx with rfl|rfl|rfl <;> decide

private def Ratio (k p W N : ℕ) : Prop :=
  N < W ∧ ∀ a, 1 < a → a ≤ p → a^k ≤ N ∧ W*(a-1)^k ≤ a^k*N

private lemma ratio_one {p i : ℕ} (pp : 0 < p) (hi : 0 < i) : Ratio 1 p (weight p i) (p^i) := by
  refine ⟨larger hi,fun a ha ap => ?_⟩
  rw [pow_one,pow_one]
  exact ⟨ap.trans (Nat.le_self_pow hi.ne' _),single_ratio pp ap⟩

private lemma prepend {p i q k W N : ℕ} (pp : 0 < p) (hi : 0 < i) (pq : p ≤ q)
    (rest : Ratio k q W N) : Ratio (k+1) p (weight p i*W) (p^i*N) := by
  obtain ⟨hw,h⟩ := rest
  refine ⟨(Nat.mul_lt_mul_of_pos_left hw (pow_pos pp i)).trans_le (Nat.mul_le_mul_right W (larger hi).le),?_⟩
  intro a ha ap
  obtain ⟨low,upper⟩ := h a ha (ap.trans pq)
  rw [pow_succ',pow_succ']
  refine ⟨Nat.mul_le_mul (ap.trans (Nat.le_self_pow hi.ne' _)) low,?_⟩
  simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul (single_ratio (i := i) pp ap) upper

private lemma valid {k p W N M T : ℕ} (ratio : Ratio k p W N)
    (size : M*N < 2*10^21) (ab : M*N < T*W) {a : ℕ} (ha : 1 < a) (ap : a ≤ p) :
    stop k T M a = false := by
  obtain ⟨low,high⟩ := ratio.2 a ha ap
  have x := Nat.mul_lt_mul_of_pos_right ab (pow_pos (Nat.sub_pos_of_lt ha) k)
  rw [mul_assoc T,mul_right_comm M] at x
  have y := x.trans_le (Nat.mul_le_mul_left _ high)
  rw [← mul_assoc T] at y
  have lt := lt_of_mul_lt_mul_right y (Nat.zero_le N)
  have lt' := (Nat.mul_le_mul_left M low).trans_lt size
  simp only [stop,decide_eq_false_iff_not]
  omega

private lemma visit_ok {k v T M p i : ℕ} {key : ℕ → Bool} {f : ℕ → ℕ → Bool} {xs : List ℕ}
    (sorted : xs.Pairwise (· < ·)) (small : ∀ a ∈ xs, 1 < a ∧ a < 12001)
    (fast : k = 2 → i = 1 → last (T*(p+1)) (M*p) = true → f p i = true)
    (ok : visit k v T M key f xs = true) (hit : key p = true)
    (mem : p ∈ xs ∨ 12001 ≤ p)
    (go : ∀ a, 1 < a → a ≤ p → stop k T M a = false)
    (growth : T*(p+1) < M*p) (gap : v+2 ≤ p) (hi : 1 ≤ i) (cap : i ≤ 4)
    (sz : M*p^i*p^(k-1) < 2*10^21) (good : viable (T*weight p i) = true) : f p i = true := by
  induction xs with
  | nil =>
    have h := mem.resolve_left (by simp)
    rw [visit,go 12001 (by decide) h] at ok
    contradiction
  | cons a xs ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp sorted
    obtain ⟨lo,up⟩ := small a (by simp)
    have le : a ≤ p := by
      rcases mem with m|m
      · rcases List.mem_cons.mp m with rfl|m
        · omega
        exact (h p m).le
      omega
    rw [visit,go a lo le,Bool.false_or,Bool.and_eq_true] at ok
    rcases mem with m|m
    · rcases List.mem_cons.mp m with rfl|m
      · have im : i ∈ List.range' 1 4 := by simp; omega
        have test := ok.1
        simp only [hit,Bool.not_true,gap.not_gt,growth.not_ge,or_self,decide_false,Bool.false_or] at test
        split at test
        · rename_i hs
          have one : i = 1 := by
            by_contra h
            have h₂ := Nat.pow_le_pow_right (show 0 < p by omega) (show 2 ≤ i by omega)
            rw [hs.1,show 2-1=1 by decide,pow_one] at sz
            have y := lt_of_le_of_lt (Nat.mul_le_mul_right p (Nat.mul_le_mul_left M h₂)) sz
            rw [sq,← mul_assoc] at y
            exact hs.2.not_gt y
          exact fast hs.1 one test
        · simpa only [sz.not_ge,decide_false,good,Bool.not_true,Bool.false_or] using List.all_eq_true.mp test i im
      exact ih hs (fun a ma => small a (List.mem_cons_of_mem _ ma)) ok.2 (Or.inl m)
    exact ih hs (fun a ma => small a (List.mem_cons_of_mem _ ma)) ok.2 (Or.inr m)

private lemma ratio_gap {p i T M N W x : ℕ} (hi : 0 < i) (hu : x < T) (tail : N < W)
    (eq : T*weight p i*W = M*p^i*N+x) : T*(p+1) < M*p := by
  have lt : T*weight p i < M*p^i := by
    by_contra! bad
    have g := Nat.mul_le_mul_right N bad
    have h := Nat.mul_le_mul_left (T*weight p i) tail
    rw [Nat.succ_eq_add_one,mul_add,mul_one] at h
    have q := Nat.le_mul_of_pos_right T (positive p i)
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have z : p^i*(p+1) ≤ weight p (i+1) := by
    rw [weight,mul_add,mul_one,← pow_succ,add_comm (weight p i)]
    exact Nat.add_le_add_left (show p^i ≤ weight p i from by cases i with
      | zero => simp [weight]
      | succ j => exact (larger (Nat.succ_pos j)).le) _
  have h := lt_of_le_of_lt (Nat.mul_le_mul_left T z) lt
  rw [mul_comm (p^i),← mul_assoc,pow_succ',← mul_assoc] at h
  exact lt_of_mul_lt_mul_right h (Nat.zero_le _)

private lemma advance {d b k v T M p i q W N x : ℕ} (h : walk d b (k+1) v T M = true)
    (key : pass d b (k+1) v p = true)
    (pp : p.Prime) (lo : 41 ≤ p) (gap : v+2 ≤ p) (hi : 0 < i) (cap : i ≤ 4)
    (pq : p ≤ q) (tail : Ratio (k+1) q W N)
    (eq : T*weight p i*W = M*p^i*N+x) (hx : 0 < x) (up : x < T)
    (sz : M*p^i*N < 2*10^21) (good : viable (T*weight p i) = true) :
    walk d b k p (T*weight p i) (M*p^i) = true := by
  have growth := ratio_gap hi up tail.1 eq
  have r := prepend pp.pos hi pq tail
  rw [mul_assoc T,mul_assoc M] at eq
  rw [mul_assoc M] at sz
  have lt : T < M := by
    by_contra! bad
    have y := Nat.mul_le_mul_left T r.1
    rw [Nat.succ_eq_add_one,mul_add,mul_one] at y
    have z := Nat.mul_le_mul_right (p^i*N) bad
    omega
  have mem : p ∈ primes ∨ 12001 ≤ p := by
    by_cases h : 12001 ≤ p
    · exact Or.inr h
    left
    rw [prime_list,List.mem_filter,beq_iff_eq]
    have odd := pp.eq_two_or_odd
    refine ⟨?_,pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)⟩
    rw [List.mem_range']
    exact ⟨(p-41)/2,by omega,by omega⟩
  have sorted : primes.Pairwise (· < ·) := by
    rw [prime_list]
    exact List.Pairwise.filter _ (List.pairwise_lt_range' 2 (by decide))
  have small : ∀ a ∈ primes, 1 < a ∧ a < 12001 := by
    intro a ha
    rw [prime_list,List.mem_filter,List.mem_range'] at ha
    obtain ⟨⟨l,hh,rfl⟩,_⟩ := ha
    omega
  have room : M*(T/(M-T)+1)^(k+2) < 2*10^21 := by
    have lo : T/(M-T)+1 ≤ p := by
      have z : T < p*(M-T) := by
        rw [Nat.mul_sub,mul_comm p M,mul_comm p T]
        rw [mul_add,mul_one] at growth
        omega
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < M-T)).mpr z
    have val := (r.2 p (by omega) le_rfl).1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left M ((Nat.pow_le_pow_left lo _).trans val)) sz
  rw [walk,show decide (M ≤ T ∨ 2*10^21 ≤ M*(T/(M-T)+1)^(k+2)) = false by
    exact decide_eq_false (not_or.mpr ⟨lt.not_ge, room.not_ge⟩),Bool.false_or] at h
  have fast : k+2 = 2 → i = 1 → last (T*(p+1)) (M*p) = true →
      walk d b k p (T*weight p i) (M*p^i) = true := by
    intro h hi c
    have hz : k = 0 := by omega
    subst k i
    simpa [walk,weight,add_comm 1] using c
  apply visit_ok sorted small fast h key mem (fun a ha ap => valid r sz (by omega) ha ap) growth gap hi cap _ good
  have low := (tail.2 p (by omega) pq).1
  rw [show k+2-1 = k+1 by omega,mul_assoc M]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ low)).trans_lt sz
set_option maxHeartbeats 1400000 in
private lemma exceptional {p q r s t u k l m o F S L d : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 41 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hu : 0 < u) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (sub : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*F*p*q*r*s)
    (size : F*p^u*q^k*r^l*s^m*t^o < 10^21)
    (coef : (2*F-S)*L ≤ 4*S) (limit : 10^21 ≤ F*L^5*41^4)
    (fb : 76167 ∣ F) (sh : 18 < S) (dp : 0 < d) (cert : ∀ b < d*8, walk d b 4 39 S (2*F) = true)
    (x : ℕ) (xx : x = 2 ∨ x = 6 ∨ x = 18)
    (e : S*weight p u*weight q k*weight r l*weight s m*weight t o =
      2*(F*p^u*q^k*r^l*s^m*t^o)+x) : False := by
  have vol := volume pp qp rp sp pq qr rs st sub coef
  obtain ⟨cu,ck,cl,cm,co⟩ := count (by decide) limit hp (by omega) (by omega) (by omega)
    (by omega) hu hk hl hm ho vol.2 size
  have hx : 0 < x := by omega
  have db : 76167 ∣ 2*(F*p^u*q^k*r^l*s^m*t^o) := by
    apply dvd_mul_of_dvd_right
    iterate 5 apply dvd_mul_of_dvd_left
    exact fb
  have ok {a : ℕ} (ha : a ∣ S*weight p u*weight q k*weight r l*weight s m*weight t o) :=
    viable_of_dvd xx e ((by decide : 27 ∣ 76167).trans db) ((by decide : 7 ∣ 76167).trans db)
      ((by decide : 13 ∣ 76167).trans db) ((by decide : 31 ∣ 76167).trans db) ha
  have z := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  simp only [← mul_assoc] at e z
  have rt := ratio_one tp.pos ho
  have ts := prepend sp.pos hm (by omega) rt
  have tr := prepend rp.pos hl (by omega) ts
  have tq := prepend qp.pos hk (by omega) tr
  have gs : x < S := by omega
  have gp := gs.trans_le (Nat.le_mul_of_pos_right S (positive p u))
  have gq := gp.trans_le (Nat.le_mul_of_pos_right _ (positive q k))
  have gr := gq.trans_le (Nat.le_mul_of_pos_right _ (positive r l))
  have gt := gr.trans_le (Nat.le_mul_of_pos_right _ (positive s m))
  have vp := ok (a := S*weight p u) (by
    iterate 4 apply dvd_mul_of_dvd_left
    exact dvd_refl _)
  have vq := ok (a := S*weight p u*weight q k) (by
    iterate 3 apply dvd_mul_of_dvd_left
    exact dvd_refl _)
  have vr := ok (a := S*weight p u*weight q k*weight r l) (by
    iterate 2 apply dvd_mul_of_dvd_left
    exact dvd_refl _)
  have vs := ok (a := S*weight p u*weight q k*weight r l*weight s m) (dvd_mul_right ..)
  have hg := Nat.mod_lt (p*37+q) dp
  have test := cert ((p*37+q)%d*8+(r/2)%8) (by omega)
  have cp := advance test (by simp [pass]) pp hp hp hu cu (by omega) tq (by simpa only [← mul_assoc] using e) hx gs
    (by simpa only [← mul_assoc] using z) vp
  have cq := advance cp (by simp [pass]; omega) qp (by omega) pq hk ck (by omega) tr (by simpa only [← mul_assoc] using e) hx gp
    (by simpa only [← mul_assoc] using z) vq
  have cr := advance cq (by simp [pass]) rp (by omega) qr hl cl (by omega) ts (by simpa only [← mul_assoc] using e) hx gq
    (by simpa only [← mul_assoc] using z) vr
  have cs := advance cr (by simp [pass]) sp (by omega) rs hm cm (by omega) rt e hx gr z vs
  have big := (((sh.trans_le (Nat.le_mul_of_pos_right S (positive p u))).trans_le
    (Nat.le_mul_of_pos_right _ (positive q k))).trans_le (Nat.le_mul_of_pos_right _ (positive r l))).trans_le
    (Nat.le_mul_of_pos_right _ (positive s m))
  exact terminal xx big tp.pos ho co z e cs


private lemma drop {a b p : ℕ} (h : a*(p+1) < b*p) : a < b := by
  by_contra! z
  exact h.not_ge (Nat.mul_le_mul z (by omega))


private def admissible (f i j : ℕ) : Prop :=
  let F := 81*7^f*13^i*31^j
  let S := 121*weight 7 f*weight 13 i*weight 31 j
  let K := Nat.gcd (2*F) S
  S < 2*F → F*(4*S/(2*F-S))^5 < 10^21 →
    2 ≤ K ∧ (K = 14 ∨ 18 < K ∨
    (f = 1 ∧ i = 2 ∧ j = 1 ∧ K = 6) ∨
    (f = 1 ∧ i = 2 ∧ j = 2 ∧ K = 18) ∨
    (f = 1 ∧ i = 2 ∧ j = 4 ∧ K = 6) ∨
    (f = 1 ∧ i = 4 ∧ j = 1 ∧ K = 2) ∨
    (f = 1 ∧ i = 4 ∧ j = 2 ∧ K = 6) ∨
    (f = 1 ∧ i = 6 ∧ j = 1 ∧ K = 2) ∨
    (f = 2 ∧ i = 2 ∧ j = 1 ∧ K = 18) ∨
    (f = 2 ∧ i = 4 ∧ j = 1 ∧ K = 6) ∨
    (f = 3 ∧ i = 2 ∧ j = 1 ∧ K = 6) ∨
    (f = 3 ∧ i = 2 ∧ j = 2 ∧ K = 18) ∨
    (f = 4 ∧ i = 2 ∧ j = 1 ∧ K = 6) ∨
    (f = 5 ∧ i = 2 ∧ j = 1 ∧ K = 18))

private instance (f i j : ℕ) : Decidable (admissible f i j) := by
  unfold admissible
  dsimp only
  infer_instance

set_option maxHeartbeats 4000000 in
private lemma cases31 {f i j : ℕ} (hf : 1 ≤ f) (uf : f < 6) (hi : 2 ≤ i)
    (ui : i < 8) (hj : 1 ≤ j) (uj : j < 5) : admissible f i j := by
  have tab : ∀ f : Fin 5, ∀ i : Fin 6, ∀ j : Fin 4,
      admissible (f.val+1) (i.val+2) (j.val+1) := by decide +kernel
  have ok := tab ⟨f-1,by omega⟩ ⟨i-2,by omega⟩ ⟨j-1,by omega⟩
  simpa only [Nat.sub_add_cancel hf,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj] using ok

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert121 : ∀ b < 136, walk 17 b 4 39 5668608 5941026 = true := by
  have block0 : walk 17 0 4 39 5668608 5941026 = true := by decide +kernel
  have block1 : walk 17 1 4 39 5668608 5941026 = true := by decide +kernel
  have block2 : walk 17 2 4 39 5668608 5941026 = true := by decide +kernel
  have block3 : walk 17 3 4 39 5668608 5941026 = true := by decide +kernel
  have block4 : walk 17 4 4 39 5668608 5941026 = true := by decide +kernel
  have block5 : walk 17 5 4 39 5668608 5941026 = true := by decide +kernel
  have block6 : walk 17 6 4 39 5668608 5941026 = true := by decide +kernel
  have block7 : walk 17 7 4 39 5668608 5941026 = true := by decide +kernel
  have block8 : walk 17 8 4 39 5668608 5941026 = true := by decide +kernel
  have block9 : walk 17 9 4 39 5668608 5941026 = true := by decide +kernel
  have block10 : walk 17 10 4 39 5668608 5941026 = true := by decide +kernel
  have block11 : walk 17 11 4 39 5668608 5941026 = true := by decide +kernel
  have block12 : walk 17 12 4 39 5668608 5941026 = true := by decide +kernel
  have block13 : walk 17 13 4 39 5668608 5941026 = true := by decide +kernel
  have block14 : walk 17 14 4 39 5668608 5941026 = true := by decide +kernel
  have block15 : walk 17 15 4 39 5668608 5941026 = true := by decide +kernel
  have block16 : walk 17 16 4 39 5668608 5941026 = true := by decide +kernel
  have block17 : walk 17 17 4 39 5668608 5941026 = true := by decide +kernel
  have block18 : walk 17 18 4 39 5668608 5941026 = true := by decide +kernel
  have block19 : walk 17 19 4 39 5668608 5941026 = true := by decide +kernel
  have block20 : walk 17 20 4 39 5668608 5941026 = true := by decide +kernel
  have block21 : walk 17 21 4 39 5668608 5941026 = true := by decide +kernel
  have block22 : walk 17 22 4 39 5668608 5941026 = true := by decide +kernel
  have block23 : walk 17 23 4 39 5668608 5941026 = true := by decide +kernel
  have block24 : walk 17 24 4 39 5668608 5941026 = true := by decide +kernel
  have block25 : walk 17 25 4 39 5668608 5941026 = true := by decide +kernel
  have block26 : walk 17 26 4 39 5668608 5941026 = true := by decide +kernel
  have block27 : walk 17 27 4 39 5668608 5941026 = true := by decide +kernel
  have block28 : walk 17 28 4 39 5668608 5941026 = true := by decide +kernel
  have block29 : walk 17 29 4 39 5668608 5941026 = true := by decide +kernel
  have block30 : walk 17 30 4 39 5668608 5941026 = true := by decide +kernel
  have block31 : walk 17 31 4 39 5668608 5941026 = true := by decide +kernel
  have block32 : walk 17 32 4 39 5668608 5941026 = true := by decide +kernel
  have block33 : walk 17 33 4 39 5668608 5941026 = true := by decide +kernel
  have block34 : walk 17 34 4 39 5668608 5941026 = true := by decide +kernel
  have block35 : walk 17 35 4 39 5668608 5941026 = true := by decide +kernel
  have block36 : walk 17 36 4 39 5668608 5941026 = true := by decide +kernel
  have block37 : walk 17 37 4 39 5668608 5941026 = true := by decide +kernel
  have block38 : walk 17 38 4 39 5668608 5941026 = true := by decide +kernel
  have block39 : walk 17 39 4 39 5668608 5941026 = true := by decide +kernel
  have block40 : walk 17 40 4 39 5668608 5941026 = true := by decide +kernel
  have block41 : walk 17 41 4 39 5668608 5941026 = true := by decide +kernel
  have block42 : walk 17 42 4 39 5668608 5941026 = true := by decide +kernel
  have block43 : walk 17 43 4 39 5668608 5941026 = true := by decide +kernel
  have block44 : walk 17 44 4 39 5668608 5941026 = true := by decide +kernel
  have block45 : walk 17 45 4 39 5668608 5941026 = true := by decide +kernel
  have block46 : walk 17 46 4 39 5668608 5941026 = true := by decide +kernel
  have block47 : walk 17 47 4 39 5668608 5941026 = true := by decide +kernel
  have block48 : walk 17 48 4 39 5668608 5941026 = true := by decide +kernel
  have block49 : walk 17 49 4 39 5668608 5941026 = true := by decide +kernel
  have block50 : walk 17 50 4 39 5668608 5941026 = true := by decide +kernel
  have block51 : walk 17 51 4 39 5668608 5941026 = true := by decide +kernel
  have block52 : walk 17 52 4 39 5668608 5941026 = true := by decide +kernel
  have block53 : walk 17 53 4 39 5668608 5941026 = true := by decide +kernel
  have block54 : walk 17 54 4 39 5668608 5941026 = true := by decide +kernel
  have block55 : walk 17 55 4 39 5668608 5941026 = true := by decide +kernel
  have block56 : walk 17 56 4 39 5668608 5941026 = true := by decide +kernel
  have block57 : walk 17 57 4 39 5668608 5941026 = true := by decide +kernel
  have block58 : walk 17 58 4 39 5668608 5941026 = true := by decide +kernel
  have block59 : walk 17 59 4 39 5668608 5941026 = true := by decide +kernel
  have block60 : walk 17 60 4 39 5668608 5941026 = true := by decide +kernel
  have block61 : walk 17 61 4 39 5668608 5941026 = true := by decide +kernel
  have block62 : walk 17 62 4 39 5668608 5941026 = true := by decide +kernel
  have block63 : walk 17 63 4 39 5668608 5941026 = true := by decide +kernel
  have block64 : walk 17 64 4 39 5668608 5941026 = true := by decide +kernel
  have block65 : walk 17 65 4 39 5668608 5941026 = true := by decide +kernel
  have block66 : walk 17 66 4 39 5668608 5941026 = true := by decide +kernel
  have block67 : walk 17 67 4 39 5668608 5941026 = true := by decide +kernel
  have block68 : walk 17 68 4 39 5668608 5941026 = true := by decide +kernel
  have block69 : walk 17 69 4 39 5668608 5941026 = true := by decide +kernel
  have block70 : walk 17 70 4 39 5668608 5941026 = true := by decide +kernel
  have block71 : walk 17 71 4 39 5668608 5941026 = true := by decide +kernel
  have block72 : walk 17 72 4 39 5668608 5941026 = true := by decide +kernel
  have block73 : walk 17 73 4 39 5668608 5941026 = true := by decide +kernel
  have block74 : walk 17 74 4 39 5668608 5941026 = true := by decide +kernel
  have block75 : walk 17 75 4 39 5668608 5941026 = true := by decide +kernel
  have block76 : walk 17 76 4 39 5668608 5941026 = true := by decide +kernel
  have block77 : walk 17 77 4 39 5668608 5941026 = true := by decide +kernel
  have block78 : walk 17 78 4 39 5668608 5941026 = true := by decide +kernel
  have block79 : walk 17 79 4 39 5668608 5941026 = true := by decide +kernel
  have block80 : walk 17 80 4 39 5668608 5941026 = true := by decide +kernel
  have block81 : walk 17 81 4 39 5668608 5941026 = true := by decide +kernel
  have block82 : walk 17 82 4 39 5668608 5941026 = true := by decide +kernel
  have block83 : walk 17 83 4 39 5668608 5941026 = true := by decide +kernel
  have block84 : walk 17 84 4 39 5668608 5941026 = true := by decide +kernel
  have block85 : walk 17 85 4 39 5668608 5941026 = true := by decide +kernel
  have block86 : walk 17 86 4 39 5668608 5941026 = true := by decide +kernel
  have block87 : walk 17 87 4 39 5668608 5941026 = true := by decide +kernel
  have block88 : walk 17 88 4 39 5668608 5941026 = true := by decide +kernel
  have block89 : walk 17 89 4 39 5668608 5941026 = true := by decide +kernel
  have block90 : walk 17 90 4 39 5668608 5941026 = true := by decide +kernel
  have block91 : walk 17 91 4 39 5668608 5941026 = true := by decide +kernel
  have block92 : walk 17 92 4 39 5668608 5941026 = true := by decide +kernel
  have block93 : walk 17 93 4 39 5668608 5941026 = true := by decide +kernel
  have block94 : walk 17 94 4 39 5668608 5941026 = true := by decide +kernel
  have block95 : walk 17 95 4 39 5668608 5941026 = true := by decide +kernel
  have block96 : walk 17 96 4 39 5668608 5941026 = true := by decide +kernel
  have block97 : walk 17 97 4 39 5668608 5941026 = true := by decide +kernel
  have block98 : walk 17 98 4 39 5668608 5941026 = true := by decide +kernel
  have block99 : walk 17 99 4 39 5668608 5941026 = true := by decide +kernel
  have block100 : walk 17 100 4 39 5668608 5941026 = true := by decide +kernel
  have block101 : walk 17 101 4 39 5668608 5941026 = true := by decide +kernel
  have block102 : walk 17 102 4 39 5668608 5941026 = true := by decide +kernel
  have block103 : walk 17 103 4 39 5668608 5941026 = true := by decide +kernel
  have block104 : walk 17 104 4 39 5668608 5941026 = true := by decide +kernel
  have block105 : walk 17 105 4 39 5668608 5941026 = true := by decide +kernel
  have block106 : walk 17 106 4 39 5668608 5941026 = true := by decide +kernel
  have block107 : walk 17 107 4 39 5668608 5941026 = true := by decide +kernel
  have block108 : walk 17 108 4 39 5668608 5941026 = true := by decide +kernel
  have block109 : walk 17 109 4 39 5668608 5941026 = true := by decide +kernel
  have block110 : walk 17 110 4 39 5668608 5941026 = true := by decide +kernel
  have block111 : walk 17 111 4 39 5668608 5941026 = true := by decide +kernel
  have block112 : walk 17 112 4 39 5668608 5941026 = true := by decide +kernel
  have block113 : walk 17 113 4 39 5668608 5941026 = true := by decide +kernel
  have block114 : walk 17 114 4 39 5668608 5941026 = true := by decide +kernel
  have block115 : walk 17 115 4 39 5668608 5941026 = true := by decide +kernel
  have block116 : walk 17 116 4 39 5668608 5941026 = true := by decide +kernel
  have block117 : walk 17 117 4 39 5668608 5941026 = true := by decide +kernel
  have block118 : walk 17 118 4 39 5668608 5941026 = true := by decide +kernel
  have block119 : walk 17 119 4 39 5668608 5941026 = true := by decide +kernel
  have block120 : walk 17 120 4 39 5668608 5941026 = true := by decide +kernel
  have block121 : walk 17 121 4 39 5668608 5941026 = true := by decide +kernel
  have block122 : walk 17 122 4 39 5668608 5941026 = true := by decide +kernel
  have block123 : walk 17 123 4 39 5668608 5941026 = true := by decide +kernel
  have block124 : walk 17 124 4 39 5668608 5941026 = true := by decide +kernel
  have block125 : walk 17 125 4 39 5668608 5941026 = true := by decide +kernel
  have block126 : walk 17 126 4 39 5668608 5941026 = true := by decide +kernel
  have block127 : walk 17 127 4 39 5668608 5941026 = true := by decide +kernel
  have block128 : walk 17 128 4 39 5668608 5941026 = true := by decide +kernel
  have block129 : walk 17 129 4 39 5668608 5941026 = true := by decide +kernel
  have block130 : walk 17 130 4 39 5668608 5941026 = true := by decide +kernel
  have block131 : walk 17 131 4 39 5668608 5941026 = true := by decide +kernel
  have block132 : walk 17 132 4 39 5668608 5941026 = true := by decide +kernel
  have block133 : walk 17 133 4 39 5668608 5941026 = true := by decide +kernel
  have block134 : walk 17 134 4 39 5668608 5941026 = true := by decide +kernel
  have block135 : walk 17 135 4 39 5668608 5941026 = true := by decide +kernel
  intro b hb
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
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74
  · exact block75
  · exact block76
  · exact block77
  · exact block78
  · exact block79
  · exact block80
  · exact block81
  · exact block82
  · exact block83
  · exact block84
  · exact block85
  · exact block86
  · exact block87
  · exact block88
  · exact block89
  · exact block90
  · exact block91
  · exact block92
  · exact block93
  · exact block94
  · exact block95
  · exact block96
  · exact block97
  · exact block98
  · exact block99
  · exact block100
  · exact block101
  · exact block102
  · exact block103
  · exact block104
  · exact block105
  · exact block106
  · exact block107
  · exact block108
  · exact block109
  · exact block110
  · exact block111
  · exact block112
  · exact block113
  · exact block114
  · exact block115
  · exact block116
  · exact block117
  · exact block118
  · exact block119
  · exact block120
  · exact block121
  · exact block122
  · exact block123
  · exact block124
  · exact block125
  · exact block126
  · exact block127
  · exact block128
  · exact block129
  · exact block130
  · exact block131
  · exact block132
  · exact block133
  · exact block134
  · exact block135

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert122 : ∀ b < 24, walk 3 b 4 39 175903992 184171806 = true := by
  have block0 : walk 3 0 4 39 175903992 184171806 = true := by decide +kernel
  have block1 : walk 3 1 4 39 175903992 184171806 = true := by decide +kernel
  have block2 : walk 3 2 4 39 175903992 184171806 = true := by decide +kernel
  have block3 : walk 3 3 4 39 175903992 184171806 = true := by decide +kernel
  have block4 : walk 3 4 4 39 175903992 184171806 = true := by decide +kernel
  have block5 : walk 3 5 4 39 175903992 184171806 = true := by decide +kernel
  have block6 : walk 3 6 4 39 175903992 184171806 = true := by decide +kernel
  have block7 : walk 3 7 4 39 175903992 184171806 = true := by decide +kernel
  have block8 : walk 3 8 4 39 175903992 184171806 = true := by decide +kernel
  have block9 : walk 3 9 4 39 175903992 184171806 = true := by decide +kernel
  have block10 : walk 3 10 4 39 175903992 184171806 = true := by decide +kernel
  have block11 : walk 3 11 4 39 175903992 184171806 = true := by decide +kernel
  have block12 : walk 3 12 4 39 175903992 184171806 = true := by decide +kernel
  have block13 : walk 3 13 4 39 175903992 184171806 = true := by decide +kernel
  have block14 : walk 3 14 4 39 175903992 184171806 = true := by decide +kernel
  have block15 : walk 3 15 4 39 175903992 184171806 = true := by decide +kernel
  have block16 : walk 3 16 4 39 175903992 184171806 = true := by decide +kernel
  have block17 : walk 3 17 4 39 175903992 184171806 = true := by decide +kernel
  have block18 : walk 3 18 4 39 175903992 184171806 = true := by decide +kernel
  have block19 : walk 3 19 4 39 175903992 184171806 = true := by decide +kernel
  have block20 : walk 3 20 4 39 175903992 184171806 = true := by decide +kernel
  have block21 : walk 3 21 4 39 175903992 184171806 = true := by decide +kernel
  have block22 : walk 3 22 4 39 175903992 184171806 = true := by decide +kernel
  have block23 : walk 3 23 4 39 175903992 184171806 = true := by decide +kernel
  intro b hb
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
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert124 : ∀ b < 8, walk 1 b 4 39 169049404920 176989105566 = true := by
  have block0 : walk 1 0 4 39 169049404920 176989105566 = true := by decide +kernel
  have block1 : walk 1 1 4 39 169049404920 176989105566 = true := by decide +kernel
  have block2 : walk 1 2 4 39 169049404920 176989105566 = true := by decide +kernel
  have block3 : walk 1 3 4 39 169049404920 176989105566 = true := by decide +kernel
  have block4 : walk 1 4 4 39 169049404920 176989105566 = true := by decide +kernel
  have block5 : walk 1 5 4 39 169049404920 176989105566 = true := by decide +kernel
  have block6 : walk 1 6 4 39 169049404920 176989105566 = true := by decide +kernel
  have block7 : walk 1 7 4 39 169049404920 176989105566 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert141 : ∀ b < 56, walk 7 b 4 39 958428416 1004033394 = true := by
  have block0 : walk 7 0 4 39 958428416 1004033394 = true := by decide +kernel
  have block1 : walk 7 1 4 39 958428416 1004033394 = true := by decide +kernel
  have block2 : walk 7 2 4 39 958428416 1004033394 = true := by decide +kernel
  have block3 : walk 7 3 4 39 958428416 1004033394 = true := by decide +kernel
  have block4 : walk 7 4 4 39 958428416 1004033394 = true := by decide +kernel
  have block5 : walk 7 5 4 39 958428416 1004033394 = true := by decide +kernel
  have block6 : walk 7 6 4 39 958428416 1004033394 = true := by decide +kernel
  have block7 : walk 7 7 4 39 958428416 1004033394 = true := by decide +kernel
  have block8 : walk 7 8 4 39 958428416 1004033394 = true := by decide +kernel
  have block9 : walk 7 9 4 39 958428416 1004033394 = true := by decide +kernel
  have block10 : walk 7 10 4 39 958428416 1004033394 = true := by decide +kernel
  have block11 : walk 7 11 4 39 958428416 1004033394 = true := by decide +kernel
  have block12 : walk 7 12 4 39 958428416 1004033394 = true := by decide +kernel
  have block13 : walk 7 13 4 39 958428416 1004033394 = true := by decide +kernel
  have block14 : walk 7 14 4 39 958428416 1004033394 = true := by decide +kernel
  have block15 : walk 7 15 4 39 958428416 1004033394 = true := by decide +kernel
  have block16 : walk 7 16 4 39 958428416 1004033394 = true := by decide +kernel
  have block17 : walk 7 17 4 39 958428416 1004033394 = true := by decide +kernel
  have block18 : walk 7 18 4 39 958428416 1004033394 = true := by decide +kernel
  have block19 : walk 7 19 4 39 958428416 1004033394 = true := by decide +kernel
  have block20 : walk 7 20 4 39 958428416 1004033394 = true := by decide +kernel
  have block21 : walk 7 21 4 39 958428416 1004033394 = true := by decide +kernel
  have block22 : walk 7 22 4 39 958428416 1004033394 = true := by decide +kernel
  have block23 : walk 7 23 4 39 958428416 1004033394 = true := by decide +kernel
  have block24 : walk 7 24 4 39 958428416 1004033394 = true := by decide +kernel
  have block25 : walk 7 25 4 39 958428416 1004033394 = true := by decide +kernel
  have block26 : walk 7 26 4 39 958428416 1004033394 = true := by decide +kernel
  have block27 : walk 7 27 4 39 958428416 1004033394 = true := by decide +kernel
  have block28 : walk 7 28 4 39 958428416 1004033394 = true := by decide +kernel
  have block29 : walk 7 29 4 39 958428416 1004033394 = true := by decide +kernel
  have block30 : walk 7 30 4 39 958428416 1004033394 = true := by decide +kernel
  have block31 : walk 7 31 4 39 958428416 1004033394 = true := by decide +kernel
  have block32 : walk 7 32 4 39 958428416 1004033394 = true := by decide +kernel
  have block33 : walk 7 33 4 39 958428416 1004033394 = true := by decide +kernel
  have block34 : walk 7 34 4 39 958428416 1004033394 = true := by decide +kernel
  have block35 : walk 7 35 4 39 958428416 1004033394 = true := by decide +kernel
  have block36 : walk 7 36 4 39 958428416 1004033394 = true := by decide +kernel
  have block37 : walk 7 37 4 39 958428416 1004033394 = true := by decide +kernel
  have block38 : walk 7 38 4 39 958428416 1004033394 = true := by decide +kernel
  have block39 : walk 7 39 4 39 958428416 1004033394 = true := by decide +kernel
  have block40 : walk 7 40 4 39 958428416 1004033394 = true := by decide +kernel
  have block41 : walk 7 41 4 39 958428416 1004033394 = true := by decide +kernel
  have block42 : walk 7 42 4 39 958428416 1004033394 = true := by decide +kernel
  have block43 : walk 7 43 4 39 958428416 1004033394 = true := by decide +kernel
  have block44 : walk 7 44 4 39 958428416 1004033394 = true := by decide +kernel
  have block45 : walk 7 45 4 39 958428416 1004033394 = true := by decide +kernel
  have block46 : walk 7 46 4 39 958428416 1004033394 = true := by decide +kernel
  have block47 : walk 7 47 4 39 958428416 1004033394 = true := by decide +kernel
  have block48 : walk 7 48 4 39 958428416 1004033394 = true := by decide +kernel
  have block49 : walk 7 49 4 39 958428416 1004033394 = true := by decide +kernel
  have block50 : walk 7 50 4 39 958428416 1004033394 = true := by decide +kernel
  have block51 : walk 7 51 4 39 958428416 1004033394 = true := by decide +kernel
  have block52 : walk 7 52 4 39 958428416 1004033394 = true := by decide +kernel
  have block53 : walk 7 53 4 39 958428416 1004033394 = true := by decide +kernel
  have block54 : walk 7 54 4 39 958428416 1004033394 = true := by decide +kernel
  have block55 : walk 7 55 4 39 958428416 1004033394 = true := by decide +kernel
  intro b hb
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
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert142 : ∀ b < 8, walk 1 b 4 39 29741231784 31125035214 = true := by
  have block0 : walk 1 0 4 39 29741231784 31125035214 = true := by decide +kernel
  have block1 : walk 1 1 4 39 29741231784 31125035214 = true := by decide +kernel
  have block2 : walk 1 2 4 39 29741231784 31125035214 = true := by decide +kernel
  have block3 : walk 1 3 4 39 29741231784 31125035214 = true := by decide +kernel
  have block4 : walk 1 4 4 39 29741231784 31125035214 = true := by decide +kernel
  have block5 : walk 1 5 4 39 29741231784 31125035214 = true := by decide +kernel
  have block6 : walk 1 6 4 39 29741231784 31125035214 = true := by decide +kernel
  have block7 : walk 1 7 4 39 29741231784 31125035214 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert161 : ∀ b < 8, walk 1 b 4 39 161974835968 169681643586 = true := by
  have block0 : walk 1 0 4 39 161974835968 169681643586 = true := by decide +kernel
  have block1 : walk 1 1 4 39 161974835968 169681643586 = true := by decide +kernel
  have block2 : walk 1 2 4 39 161974835968 169681643586 = true := by decide +kernel
  have block3 : walk 1 3 4 39 161974835968 169681643586 = true := by decide +kernel
  have block4 : walk 1 4 4 39 161974835968 169681643586 = true := by decide +kernel
  have block5 : walk 1 5 4 39 161974835968 169681643586 = true := by decide +kernel
  have block6 : walk 1 6 4 39 161974835968 169681643586 = true := by decide +kernel
  have block7 : walk 1 7 4 39 161974835968 169681643586 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert221 : ∀ b < 184, walk 23 b 4 39 40388832 41587182 = true := by
  have block0 : walk 23 0 4 39 40388832 41587182 = true := by decide +kernel
  have block1 : walk 23 1 4 39 40388832 41587182 = true := by decide +kernel
  have block2 : walk 23 2 4 39 40388832 41587182 = true := by decide +kernel
  have block3 : walk 23 3 4 39 40388832 41587182 = true := by decide +kernel
  have block4 : walk 23 4 4 39 40388832 41587182 = true := by decide +kernel
  have block5 : walk 23 5 4 39 40388832 41587182 = true := by decide +kernel
  have block6 : walk 23 6 4 39 40388832 41587182 = true := by decide +kernel
  have block7 : walk 23 7 4 39 40388832 41587182 = true := by decide +kernel
  have block8 : walk 23 8 4 39 40388832 41587182 = true := by decide +kernel
  have block9 : walk 23 9 4 39 40388832 41587182 = true := by decide +kernel
  have block10 : walk 23 10 4 39 40388832 41587182 = true := by decide +kernel
  have block11 : walk 23 11 4 39 40388832 41587182 = true := by decide +kernel
  have block12 : walk 23 12 4 39 40388832 41587182 = true := by decide +kernel
  have block13 : walk 23 13 4 39 40388832 41587182 = true := by decide +kernel
  have block14 : walk 23 14 4 39 40388832 41587182 = true := by decide +kernel
  have block15 : walk 23 15 4 39 40388832 41587182 = true := by decide +kernel
  have block16 : walk 23 16 4 39 40388832 41587182 = true := by decide +kernel
  have block17 : walk 23 17 4 39 40388832 41587182 = true := by decide +kernel
  have block18 : walk 23 18 4 39 40388832 41587182 = true := by decide +kernel
  have block19 : walk 23 19 4 39 40388832 41587182 = true := by decide +kernel
  have block20 : walk 23 20 4 39 40388832 41587182 = true := by decide +kernel
  have block21 : walk 23 21 4 39 40388832 41587182 = true := by decide +kernel
  have block22 : walk 23 22 4 39 40388832 41587182 = true := by decide +kernel
  have block23 : walk 23 23 4 39 40388832 41587182 = true := by decide +kernel
  have block24 : walk 23 24 4 39 40388832 41587182 = true := by decide +kernel
  have block25 : walk 23 25 4 39 40388832 41587182 = true := by decide +kernel
  have block26 : walk 23 26 4 39 40388832 41587182 = true := by decide +kernel
  have block27 : walk 23 27 4 39 40388832 41587182 = true := by decide +kernel
  have block28 : walk 23 28 4 39 40388832 41587182 = true := by decide +kernel
  have block29 : walk 23 29 4 39 40388832 41587182 = true := by decide +kernel
  have block30 : walk 23 30 4 39 40388832 41587182 = true := by decide +kernel
  have block31 : walk 23 31 4 39 40388832 41587182 = true := by decide +kernel
  have block32 : walk 23 32 4 39 40388832 41587182 = true := by decide +kernel
  have block33 : walk 23 33 4 39 40388832 41587182 = true := by decide +kernel
  have block34 : walk 23 34 4 39 40388832 41587182 = true := by decide +kernel
  have block35 : walk 23 35 4 39 40388832 41587182 = true := by decide +kernel
  have block36 : walk 23 36 4 39 40388832 41587182 = true := by decide +kernel
  have block37 : walk 23 37 4 39 40388832 41587182 = true := by decide +kernel
  have block38 : walk 23 38 4 39 40388832 41587182 = true := by decide +kernel
  have block39 : walk 23 39 4 39 40388832 41587182 = true := by decide +kernel
  have block40 : walk 23 40 4 39 40388832 41587182 = true := by decide +kernel
  have block41 : walk 23 41 4 39 40388832 41587182 = true := by decide +kernel
  have block42 : walk 23 42 4 39 40388832 41587182 = true := by decide +kernel
  have block43 : walk 23 43 4 39 40388832 41587182 = true := by decide +kernel
  have block44 : walk 23 44 4 39 40388832 41587182 = true := by decide +kernel
  have block45 : walk 23 45 4 39 40388832 41587182 = true := by decide +kernel
  have block46 : walk 23 46 4 39 40388832 41587182 = true := by decide +kernel
  have block47 : walk 23 47 4 39 40388832 41587182 = true := by decide +kernel
  have block48 : walk 23 48 4 39 40388832 41587182 = true := by decide +kernel
  have block49 : walk 23 49 4 39 40388832 41587182 = true := by decide +kernel
  have block50 : walk 23 50 4 39 40388832 41587182 = true := by decide +kernel
  have block51 : walk 23 51 4 39 40388832 41587182 = true := by decide +kernel
  have block52 : walk 23 52 4 39 40388832 41587182 = true := by decide +kernel
  have block53 : walk 23 53 4 39 40388832 41587182 = true := by decide +kernel
  have block54 : walk 23 54 4 39 40388832 41587182 = true := by decide +kernel
  have block55 : walk 23 55 4 39 40388832 41587182 = true := by decide +kernel
  have block56 : walk 23 56 4 39 40388832 41587182 = true := by decide +kernel
  have block57 : walk 23 57 4 39 40388832 41587182 = true := by decide +kernel
  have block58 : walk 23 58 4 39 40388832 41587182 = true := by decide +kernel
  have block59 : walk 23 59 4 39 40388832 41587182 = true := by decide +kernel
  have block60 : walk 23 60 4 39 40388832 41587182 = true := by decide +kernel
  have block61 : walk 23 61 4 39 40388832 41587182 = true := by decide +kernel
  have block62 : walk 23 62 4 39 40388832 41587182 = true := by decide +kernel
  have block63 : walk 23 63 4 39 40388832 41587182 = true := by decide +kernel
  have block64 : walk 23 64 4 39 40388832 41587182 = true := by decide +kernel
  have block65 : walk 23 65 4 39 40388832 41587182 = true := by decide +kernel
  have block66 : walk 23 66 4 39 40388832 41587182 = true := by decide +kernel
  have block67 : walk 23 67 4 39 40388832 41587182 = true := by decide +kernel
  have block68 : walk 23 68 4 39 40388832 41587182 = true := by decide +kernel
  have block69 : walk 23 69 4 39 40388832 41587182 = true := by decide +kernel
  have block70 : walk 23 70 4 39 40388832 41587182 = true := by decide +kernel
  have block71 : walk 23 71 4 39 40388832 41587182 = true := by decide +kernel
  have block72 : walk 23 72 4 39 40388832 41587182 = true := by decide +kernel
  have block73 : walk 23 73 4 39 40388832 41587182 = true := by decide +kernel
  have block74 : walk 23 74 4 39 40388832 41587182 = true := by decide +kernel
  have block75 : walk 23 75 4 39 40388832 41587182 = true := by decide +kernel
  have block76 : walk 23 76 4 39 40388832 41587182 = true := by decide +kernel
  have block77 : walk 23 77 4 39 40388832 41587182 = true := by decide +kernel
  have block78 : walk 23 78 4 39 40388832 41587182 = true := by decide +kernel
  have block79 : walk 23 79 4 39 40388832 41587182 = true := by decide +kernel
  have block80 : walk 23 80 4 39 40388832 41587182 = true := by decide +kernel
  have block81 : walk 23 81 4 39 40388832 41587182 = true := by decide +kernel
  have block82 : walk 23 82 4 39 40388832 41587182 = true := by decide +kernel
  have block83 : walk 23 83 4 39 40388832 41587182 = true := by decide +kernel
  have block84 : walk 23 84 4 39 40388832 41587182 = true := by decide +kernel
  have block85 : walk 23 85 4 39 40388832 41587182 = true := by decide +kernel
  have block86 : walk 23 86 4 39 40388832 41587182 = true := by decide +kernel
  have block87 : walk 23 87 4 39 40388832 41587182 = true := by decide +kernel
  have block88 : walk 23 88 4 39 40388832 41587182 = true := by decide +kernel
  have block89 : walk 23 89 4 39 40388832 41587182 = true := by decide +kernel
  have block90 : walk 23 90 4 39 40388832 41587182 = true := by decide +kernel
  have block91 : walk 23 91 4 39 40388832 41587182 = true := by decide +kernel
  have block92 : walk 23 92 4 39 40388832 41587182 = true := by decide +kernel
  have block93 : walk 23 93 4 39 40388832 41587182 = true := by decide +kernel
  have block94 : walk 23 94 4 39 40388832 41587182 = true := by decide +kernel
  have block95 : walk 23 95 4 39 40388832 41587182 = true := by decide +kernel
  have block96 : walk 23 96 4 39 40388832 41587182 = true := by decide +kernel
  have block97 : walk 23 97 4 39 40388832 41587182 = true := by decide +kernel
  have block98 : walk 23 98 4 39 40388832 41587182 = true := by decide +kernel
  have block99 : walk 23 99 4 39 40388832 41587182 = true := by decide +kernel
  have block100 : walk 23 100 4 39 40388832 41587182 = true := by decide +kernel
  have block101 : walk 23 101 4 39 40388832 41587182 = true := by decide +kernel
  have block102 : walk 23 102 4 39 40388832 41587182 = true := by decide +kernel
  have block103 : walk 23 103 4 39 40388832 41587182 = true := by decide +kernel
  have block104 : walk 23 104 4 39 40388832 41587182 = true := by decide +kernel
  have block105 : walk 23 105 4 39 40388832 41587182 = true := by decide +kernel
  have block106 : walk 23 106 4 39 40388832 41587182 = true := by decide +kernel
  have block107 : walk 23 107 4 39 40388832 41587182 = true := by decide +kernel
  have block108 : walk 23 108 4 39 40388832 41587182 = true := by decide +kernel
  have block109 : walk 23 109 4 39 40388832 41587182 = true := by decide +kernel
  have block110 : walk 23 110 4 39 40388832 41587182 = true := by decide +kernel
  have block111 : walk 23 111 4 39 40388832 41587182 = true := by decide +kernel
  have block112 : walk 23 112 4 39 40388832 41587182 = true := by decide +kernel
  have block113 : walk 23 113 4 39 40388832 41587182 = true := by decide +kernel
  have block114 : walk 23 114 4 39 40388832 41587182 = true := by decide +kernel
  have block115 : walk 23 115 4 39 40388832 41587182 = true := by decide +kernel
  have block116 : walk 23 116 4 39 40388832 41587182 = true := by decide +kernel
  have block117 : walk 23 117 4 39 40388832 41587182 = true := by decide +kernel
  have block118 : walk 23 118 4 39 40388832 41587182 = true := by decide +kernel
  have block119 : walk 23 119 4 39 40388832 41587182 = true := by decide +kernel
  have block120 : walk 23 120 4 39 40388832 41587182 = true := by decide +kernel
  have block121 : walk 23 121 4 39 40388832 41587182 = true := by decide +kernel
  have block122 : walk 23 122 4 39 40388832 41587182 = true := by decide +kernel
  have block123 : walk 23 123 4 39 40388832 41587182 = true := by decide +kernel
  have block124 : walk 23 124 4 39 40388832 41587182 = true := by decide +kernel
  have block125 : walk 23 125 4 39 40388832 41587182 = true := by decide +kernel
  have block126 : walk 23 126 4 39 40388832 41587182 = true := by decide +kernel
  have block127 : walk 23 127 4 39 40388832 41587182 = true := by decide +kernel
  have block128 : walk 23 128 4 39 40388832 41587182 = true := by decide +kernel
  have block129 : walk 23 129 4 39 40388832 41587182 = true := by decide +kernel
  have block130 : walk 23 130 4 39 40388832 41587182 = true := by decide +kernel
  have block131 : walk 23 131 4 39 40388832 41587182 = true := by decide +kernel
  have block132 : walk 23 132 4 39 40388832 41587182 = true := by decide +kernel
  have block133 : walk 23 133 4 39 40388832 41587182 = true := by decide +kernel
  have block134 : walk 23 134 4 39 40388832 41587182 = true := by decide +kernel
  have block135 : walk 23 135 4 39 40388832 41587182 = true := by decide +kernel
  have block136 : walk 23 136 4 39 40388832 41587182 = true := by decide +kernel
  have block137 : walk 23 137 4 39 40388832 41587182 = true := by decide +kernel
  have block138 : walk 23 138 4 39 40388832 41587182 = true := by decide +kernel
  have block139 : walk 23 139 4 39 40388832 41587182 = true := by decide +kernel
  have block140 : walk 23 140 4 39 40388832 41587182 = true := by decide +kernel
  have block141 : walk 23 141 4 39 40388832 41587182 = true := by decide +kernel
  have block142 : walk 23 142 4 39 40388832 41587182 = true := by decide +kernel
  have block143 : walk 23 143 4 39 40388832 41587182 = true := by decide +kernel
  have block144 : walk 23 144 4 39 40388832 41587182 = true := by decide +kernel
  have block145 : walk 23 145 4 39 40388832 41587182 = true := by decide +kernel
  have block146 : walk 23 146 4 39 40388832 41587182 = true := by decide +kernel
  have block147 : walk 23 147 4 39 40388832 41587182 = true := by decide +kernel
  have block148 : walk 23 148 4 39 40388832 41587182 = true := by decide +kernel
  have block149 : walk 23 149 4 39 40388832 41587182 = true := by decide +kernel
  have block150 : walk 23 150 4 39 40388832 41587182 = true := by decide +kernel
  have block151 : walk 23 151 4 39 40388832 41587182 = true := by decide +kernel
  have block152 : walk 23 152 4 39 40388832 41587182 = true := by decide +kernel
  have block153 : walk 23 153 4 39 40388832 41587182 = true := by decide +kernel
  have block154 : walk 23 154 4 39 40388832 41587182 = true := by decide +kernel
  have block155 : walk 23 155 4 39 40388832 41587182 = true := by decide +kernel
  have block156 : walk 23 156 4 39 40388832 41587182 = true := by decide +kernel
  have block157 : walk 23 157 4 39 40388832 41587182 = true := by decide +kernel
  have block158 : walk 23 158 4 39 40388832 41587182 = true := by decide +kernel
  have block159 : walk 23 159 4 39 40388832 41587182 = true := by decide +kernel
  have block160 : walk 23 160 4 39 40388832 41587182 = true := by decide +kernel
  have block161 : walk 23 161 4 39 40388832 41587182 = true := by decide +kernel
  have block162 : walk 23 162 4 39 40388832 41587182 = true := by decide +kernel
  have block163 : walk 23 163 4 39 40388832 41587182 = true := by decide +kernel
  have block164 : walk 23 164 4 39 40388832 41587182 = true := by decide +kernel
  have block165 : walk 23 165 4 39 40388832 41587182 = true := by decide +kernel
  have block166 : walk 23 166 4 39 40388832 41587182 = true := by decide +kernel
  have block167 : walk 23 167 4 39 40388832 41587182 = true := by decide +kernel
  have block168 : walk 23 168 4 39 40388832 41587182 = true := by decide +kernel
  have block169 : walk 23 169 4 39 40388832 41587182 = true := by decide +kernel
  have block170 : walk 23 170 4 39 40388832 41587182 = true := by decide +kernel
  have block171 : walk 23 171 4 39 40388832 41587182 = true := by decide +kernel
  have block172 : walk 23 172 4 39 40388832 41587182 = true := by decide +kernel
  have block173 : walk 23 173 4 39 40388832 41587182 = true := by decide +kernel
  have block174 : walk 23 174 4 39 40388832 41587182 = true := by decide +kernel
  have block175 : walk 23 175 4 39 40388832 41587182 = true := by decide +kernel
  have block176 : walk 23 176 4 39 40388832 41587182 = true := by decide +kernel
  have block177 : walk 23 177 4 39 40388832 41587182 = true := by decide +kernel
  have block178 : walk 23 178 4 39 40388832 41587182 = true := by decide +kernel
  have block179 : walk 23 179 4 39 40388832 41587182 = true := by decide +kernel
  have block180 : walk 23 180 4 39 40388832 41587182 = true := by decide +kernel
  have block181 : walk 23 181 4 39 40388832 41587182 = true := by decide +kernel
  have block182 : walk 23 182 4 39 40388832 41587182 = true := by decide +kernel
  have block183 : walk 23 183 4 39 40388832 41587182 = true := by decide +kernel
  intro b hb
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
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74
  · exact block75
  · exact block76
  · exact block77
  · exact block78
  · exact block79
  · exact block80
  · exact block81
  · exact block82
  · exact block83
  · exact block84
  · exact block85
  · exact block86
  · exact block87
  · exact block88
  · exact block89
  · exact block90
  · exact block91
  · exact block92
  · exact block93
  · exact block94
  · exact block95
  · exact block96
  · exact block97
  · exact block98
  · exact block99
  · exact block100
  · exact block101
  · exact block102
  · exact block103
  · exact block104
  · exact block105
  · exact block106
  · exact block107
  · exact block108
  · exact block109
  · exact block110
  · exact block111
  · exact block112
  · exact block113
  · exact block114
  · exact block115
  · exact block116
  · exact block117
  · exact block118
  · exact block119
  · exact block120
  · exact block121
  · exact block122
  · exact block123
  · exact block124
  · exact block125
  · exact block126
  · exact block127
  · exact block128
  · exact block129
  · exact block130
  · exact block131
  · exact block132
  · exact block133
  · exact block134
  · exact block135
  · exact block136
  · exact block137
  · exact block138
  · exact block139
  · exact block140
  · exact block141
  · exact block142
  · exact block143
  · exact block144
  · exact block145
  · exact block146
  · exact block147
  · exact block148
  · exact block149
  · exact block150
  · exact block151
  · exact block152
  · exact block153
  · exact block154
  · exact block155
  · exact block156
  · exact block157
  · exact block158
  · exact block159
  · exact block160
  · exact block161
  · exact block162
  · exact block163
  · exact block164
  · exact block165
  · exact block166
  · exact block167
  · exact block168
  · exact block169
  · exact block170
  · exact block171
  · exact block172
  · exact block173
  · exact block174
  · exact block175
  · exact block176
  · exact block177
  · exact block178
  · exact block179
  · exact block180
  · exact block181
  · exact block182
  · exact block183

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert241 : ∀ b < 24, walk 3 b 4 39 6828802464 7028233758 = true := by
  have block0 : walk 3 0 4 39 6828802464 7028233758 = true := by decide +kernel
  have block1 : walk 3 1 4 39 6828802464 7028233758 = true := by decide +kernel
  have block2 : walk 3 2 4 39 6828802464 7028233758 = true := by decide +kernel
  have block3 : walk 3 3 4 39 6828802464 7028233758 = true := by decide +kernel
  have block4 : walk 3 4 4 39 6828802464 7028233758 = true := by decide +kernel
  have block5 : walk 3 5 4 39 6828802464 7028233758 = true := by decide +kernel
  have block6 : walk 3 6 4 39 6828802464 7028233758 = true := by decide +kernel
  have block7 : walk 3 7 4 39 6828802464 7028233758 = true := by decide +kernel
  have block8 : walk 3 8 4 39 6828802464 7028233758 = true := by decide +kernel
  have block9 : walk 3 9 4 39 6828802464 7028233758 = true := by decide +kernel
  have block10 : walk 3 10 4 39 6828802464 7028233758 = true := by decide +kernel
  have block11 : walk 3 11 4 39 6828802464 7028233758 = true := by decide +kernel
  have block12 : walk 3 12 4 39 6828802464 7028233758 = true := by decide +kernel
  have block13 : walk 3 13 4 39 6828802464 7028233758 = true := by decide +kernel
  have block14 : walk 3 14 4 39 6828802464 7028233758 = true := by decide +kernel
  have block15 : walk 3 15 4 39 6828802464 7028233758 = true := by decide +kernel
  have block16 : walk 3 16 4 39 6828802464 7028233758 = true := by decide +kernel
  have block17 : walk 3 17 4 39 6828802464 7028233758 = true := by decide +kernel
  have block18 : walk 3 18 4 39 6828802464 7028233758 = true := by decide +kernel
  have block19 : walk 3 19 4 39 6828802464 7028233758 = true := by decide +kernel
  have block20 : walk 3 20 4 39 6828802464 7028233758 = true := by decide +kernel
  have block21 : walk 3 21 4 39 6828802464 7028233758 = true := by decide +kernel
  have block22 : walk 3 22 4 39 6828802464 7028233758 = true := by decide +kernel
  have block23 : walk 3 23 4 39 6828802464 7028233758 = true := by decide +kernel
  intro b hb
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
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert321 : ∀ b < 184, walk 23 b 4 39 283430400 291110274 = true := by
  have block0 : walk 23 0 4 39 283430400 291110274 = true := by decide +kernel
  have block1 : walk 23 1 4 39 283430400 291110274 = true := by decide +kernel
  have block2 : walk 23 2 4 39 283430400 291110274 = true := by decide +kernel
  have block3 : walk 23 3 4 39 283430400 291110274 = true := by decide +kernel
  have block4 : walk 23 4 4 39 283430400 291110274 = true := by decide +kernel
  have block5 : walk 23 5 4 39 283430400 291110274 = true := by decide +kernel
  have block6 : walk 23 6 4 39 283430400 291110274 = true := by decide +kernel
  have block7 : walk 23 7 4 39 283430400 291110274 = true := by decide +kernel
  have block8 : walk 23 8 4 39 283430400 291110274 = true := by decide +kernel
  have block9 : walk 23 9 4 39 283430400 291110274 = true := by decide +kernel
  have block10 : walk 23 10 4 39 283430400 291110274 = true := by decide +kernel
  have block11 : walk 23 11 4 39 283430400 291110274 = true := by decide +kernel
  have block12 : walk 23 12 4 39 283430400 291110274 = true := by decide +kernel
  have block13 : walk 23 13 4 39 283430400 291110274 = true := by decide +kernel
  have block14 : walk 23 14 4 39 283430400 291110274 = true := by decide +kernel
  have block15 : walk 23 15 4 39 283430400 291110274 = true := by decide +kernel
  have block16 : walk 23 16 4 39 283430400 291110274 = true := by decide +kernel
  have block17 : walk 23 17 4 39 283430400 291110274 = true := by decide +kernel
  have block18 : walk 23 18 4 39 283430400 291110274 = true := by decide +kernel
  have block19 : walk 23 19 4 39 283430400 291110274 = true := by decide +kernel
  have block20 : walk 23 20 4 39 283430400 291110274 = true := by decide +kernel
  have block21 : walk 23 21 4 39 283430400 291110274 = true := by decide +kernel
  have block22 : walk 23 22 4 39 283430400 291110274 = true := by decide +kernel
  have block23 : walk 23 23 4 39 283430400 291110274 = true := by decide +kernel
  have block24 : walk 23 24 4 39 283430400 291110274 = true := by decide +kernel
  have block25 : walk 23 25 4 39 283430400 291110274 = true := by decide +kernel
  have block26 : walk 23 26 4 39 283430400 291110274 = true := by decide +kernel
  have block27 : walk 23 27 4 39 283430400 291110274 = true := by decide +kernel
  have block28 : walk 23 28 4 39 283430400 291110274 = true := by decide +kernel
  have block29 : walk 23 29 4 39 283430400 291110274 = true := by decide +kernel
  have block30 : walk 23 30 4 39 283430400 291110274 = true := by decide +kernel
  have block31 : walk 23 31 4 39 283430400 291110274 = true := by decide +kernel
  have block32 : walk 23 32 4 39 283430400 291110274 = true := by decide +kernel
  have block33 : walk 23 33 4 39 283430400 291110274 = true := by decide +kernel
  have block34 : walk 23 34 4 39 283430400 291110274 = true := by decide +kernel
  have block35 : walk 23 35 4 39 283430400 291110274 = true := by decide +kernel
  have block36 : walk 23 36 4 39 283430400 291110274 = true := by decide +kernel
  have block37 : walk 23 37 4 39 283430400 291110274 = true := by decide +kernel
  have block38 : walk 23 38 4 39 283430400 291110274 = true := by decide +kernel
  have block39 : walk 23 39 4 39 283430400 291110274 = true := by decide +kernel
  have block40 : walk 23 40 4 39 283430400 291110274 = true := by decide +kernel
  have block41 : walk 23 41 4 39 283430400 291110274 = true := by decide +kernel
  have block42 : walk 23 42 4 39 283430400 291110274 = true := by decide +kernel
  have block43 : walk 23 43 4 39 283430400 291110274 = true := by decide +kernel
  have block44 : walk 23 44 4 39 283430400 291110274 = true := by decide +kernel
  have block45 : walk 23 45 4 39 283430400 291110274 = true := by decide +kernel
  have block46 : walk 23 46 4 39 283430400 291110274 = true := by decide +kernel
  have block47 : walk 23 47 4 39 283430400 291110274 = true := by decide +kernel
  have block48 : walk 23 48 4 39 283430400 291110274 = true := by decide +kernel
  have block49 : walk 23 49 4 39 283430400 291110274 = true := by decide +kernel
  have block50 : walk 23 50 4 39 283430400 291110274 = true := by decide +kernel
  have block51 : walk 23 51 4 39 283430400 291110274 = true := by decide +kernel
  have block52 : walk 23 52 4 39 283430400 291110274 = true := by decide +kernel
  have block53 : walk 23 53 4 39 283430400 291110274 = true := by decide +kernel
  have block54 : walk 23 54 4 39 283430400 291110274 = true := by decide +kernel
  have block55 : walk 23 55 4 39 283430400 291110274 = true := by decide +kernel
  have block56 : walk 23 56 4 39 283430400 291110274 = true := by decide +kernel
  have block57 : walk 23 57 4 39 283430400 291110274 = true := by decide +kernel
  have block58 : walk 23 58 4 39 283430400 291110274 = true := by decide +kernel
  have block59 : walk 23 59 4 39 283430400 291110274 = true := by decide +kernel
  have block60 : walk 23 60 4 39 283430400 291110274 = true := by decide +kernel
  have block61 : walk 23 61 4 39 283430400 291110274 = true := by decide +kernel
  have block62 : walk 23 62 4 39 283430400 291110274 = true := by decide +kernel
  have block63 : walk 23 63 4 39 283430400 291110274 = true := by decide +kernel
  have block64 : walk 23 64 4 39 283430400 291110274 = true := by decide +kernel
  have block65 : walk 23 65 4 39 283430400 291110274 = true := by decide +kernel
  have block66 : walk 23 66 4 39 283430400 291110274 = true := by decide +kernel
  have block67 : walk 23 67 4 39 283430400 291110274 = true := by decide +kernel
  have block68 : walk 23 68 4 39 283430400 291110274 = true := by decide +kernel
  have block69 : walk 23 69 4 39 283430400 291110274 = true := by decide +kernel
  have block70 : walk 23 70 4 39 283430400 291110274 = true := by decide +kernel
  have block71 : walk 23 71 4 39 283430400 291110274 = true := by decide +kernel
  have block72 : walk 23 72 4 39 283430400 291110274 = true := by decide +kernel
  have block73 : walk 23 73 4 39 283430400 291110274 = true := by decide +kernel
  have block74 : walk 23 74 4 39 283430400 291110274 = true := by decide +kernel
  have block75 : walk 23 75 4 39 283430400 291110274 = true := by decide +kernel
  have block76 : walk 23 76 4 39 283430400 291110274 = true := by decide +kernel
  have block77 : walk 23 77 4 39 283430400 291110274 = true := by decide +kernel
  have block78 : walk 23 78 4 39 283430400 291110274 = true := by decide +kernel
  have block79 : walk 23 79 4 39 283430400 291110274 = true := by decide +kernel
  have block80 : walk 23 80 4 39 283430400 291110274 = true := by decide +kernel
  have block81 : walk 23 81 4 39 283430400 291110274 = true := by decide +kernel
  have block82 : walk 23 82 4 39 283430400 291110274 = true := by decide +kernel
  have block83 : walk 23 83 4 39 283430400 291110274 = true := by decide +kernel
  have block84 : walk 23 84 4 39 283430400 291110274 = true := by decide +kernel
  have block85 : walk 23 85 4 39 283430400 291110274 = true := by decide +kernel
  have block86 : walk 23 86 4 39 283430400 291110274 = true := by decide +kernel
  have block87 : walk 23 87 4 39 283430400 291110274 = true := by decide +kernel
  have block88 : walk 23 88 4 39 283430400 291110274 = true := by decide +kernel
  have block89 : walk 23 89 4 39 283430400 291110274 = true := by decide +kernel
  have block90 : walk 23 90 4 39 283430400 291110274 = true := by decide +kernel
  have block91 : walk 23 91 4 39 283430400 291110274 = true := by decide +kernel
  have block92 : walk 23 92 4 39 283430400 291110274 = true := by decide +kernel
  have block93 : walk 23 93 4 39 283430400 291110274 = true := by decide +kernel
  have block94 : walk 23 94 4 39 283430400 291110274 = true := by decide +kernel
  have block95 : walk 23 95 4 39 283430400 291110274 = true := by decide +kernel
  have block96 : walk 23 96 4 39 283430400 291110274 = true := by decide +kernel
  have block97 : walk 23 97 4 39 283430400 291110274 = true := by decide +kernel
  have block98 : walk 23 98 4 39 283430400 291110274 = true := by decide +kernel
  have block99 : walk 23 99 4 39 283430400 291110274 = true := by decide +kernel
  have block100 : walk 23 100 4 39 283430400 291110274 = true := by decide +kernel
  have block101 : walk 23 101 4 39 283430400 291110274 = true := by decide +kernel
  have block102 : walk 23 102 4 39 283430400 291110274 = true := by decide +kernel
  have block103 : walk 23 103 4 39 283430400 291110274 = true := by decide +kernel
  have block104 : walk 23 104 4 39 283430400 291110274 = true := by decide +kernel
  have block105 : walk 23 105 4 39 283430400 291110274 = true := by decide +kernel
  have block106 : walk 23 106 4 39 283430400 291110274 = true := by decide +kernel
  have block107 : walk 23 107 4 39 283430400 291110274 = true := by decide +kernel
  have block108 : walk 23 108 4 39 283430400 291110274 = true := by decide +kernel
  have block109 : walk 23 109 4 39 283430400 291110274 = true := by decide +kernel
  have block110 : walk 23 110 4 39 283430400 291110274 = true := by decide +kernel
  have block111 : walk 23 111 4 39 283430400 291110274 = true := by decide +kernel
  have block112 : walk 23 112 4 39 283430400 291110274 = true := by decide +kernel
  have block113 : walk 23 113 4 39 283430400 291110274 = true := by decide +kernel
  have block114 : walk 23 114 4 39 283430400 291110274 = true := by decide +kernel
  have block115 : walk 23 115 4 39 283430400 291110274 = true := by decide +kernel
  have block116 : walk 23 116 4 39 283430400 291110274 = true := by decide +kernel
  have block117 : walk 23 117 4 39 283430400 291110274 = true := by decide +kernel
  have block118 : walk 23 118 4 39 283430400 291110274 = true := by decide +kernel
  have block119 : walk 23 119 4 39 283430400 291110274 = true := by decide +kernel
  have block120 : walk 23 120 4 39 283430400 291110274 = true := by decide +kernel
  have block121 : walk 23 121 4 39 283430400 291110274 = true := by decide +kernel
  have block122 : walk 23 122 4 39 283430400 291110274 = true := by decide +kernel
  have block123 : walk 23 123 4 39 283430400 291110274 = true := by decide +kernel
  have block124 : walk 23 124 4 39 283430400 291110274 = true := by decide +kernel
  have block125 : walk 23 125 4 39 283430400 291110274 = true := by decide +kernel
  have block126 : walk 23 126 4 39 283430400 291110274 = true := by decide +kernel
  have block127 : walk 23 127 4 39 283430400 291110274 = true := by decide +kernel
  have block128 : walk 23 128 4 39 283430400 291110274 = true := by decide +kernel
  have block129 : walk 23 129 4 39 283430400 291110274 = true := by decide +kernel
  have block130 : walk 23 130 4 39 283430400 291110274 = true := by decide +kernel
  have block131 : walk 23 131 4 39 283430400 291110274 = true := by decide +kernel
  have block132 : walk 23 132 4 39 283430400 291110274 = true := by decide +kernel
  have block133 : walk 23 133 4 39 283430400 291110274 = true := by decide +kernel
  have block134 : walk 23 134 4 39 283430400 291110274 = true := by decide +kernel
  have block135 : walk 23 135 4 39 283430400 291110274 = true := by decide +kernel
  have block136 : walk 23 136 4 39 283430400 291110274 = true := by decide +kernel
  have block137 : walk 23 137 4 39 283430400 291110274 = true := by decide +kernel
  have block138 : walk 23 138 4 39 283430400 291110274 = true := by decide +kernel
  have block139 : walk 23 139 4 39 283430400 291110274 = true := by decide +kernel
  have block140 : walk 23 140 4 39 283430400 291110274 = true := by decide +kernel
  have block141 : walk 23 141 4 39 283430400 291110274 = true := by decide +kernel
  have block142 : walk 23 142 4 39 283430400 291110274 = true := by decide +kernel
  have block143 : walk 23 143 4 39 283430400 291110274 = true := by decide +kernel
  have block144 : walk 23 144 4 39 283430400 291110274 = true := by decide +kernel
  have block145 : walk 23 145 4 39 283430400 291110274 = true := by decide +kernel
  have block146 : walk 23 146 4 39 283430400 291110274 = true := by decide +kernel
  have block147 : walk 23 147 4 39 283430400 291110274 = true := by decide +kernel
  have block148 : walk 23 148 4 39 283430400 291110274 = true := by decide +kernel
  have block149 : walk 23 149 4 39 283430400 291110274 = true := by decide +kernel
  have block150 : walk 23 150 4 39 283430400 291110274 = true := by decide +kernel
  have block151 : walk 23 151 4 39 283430400 291110274 = true := by decide +kernel
  have block152 : walk 23 152 4 39 283430400 291110274 = true := by decide +kernel
  have block153 : walk 23 153 4 39 283430400 291110274 = true := by decide +kernel
  have block154 : walk 23 154 4 39 283430400 291110274 = true := by decide +kernel
  have block155 : walk 23 155 4 39 283430400 291110274 = true := by decide +kernel
  have block156 : walk 23 156 4 39 283430400 291110274 = true := by decide +kernel
  have block157 : walk 23 157 4 39 283430400 291110274 = true := by decide +kernel
  have block158 : walk 23 158 4 39 283430400 291110274 = true := by decide +kernel
  have block159 : walk 23 159 4 39 283430400 291110274 = true := by decide +kernel
  have block160 : walk 23 160 4 39 283430400 291110274 = true := by decide +kernel
  have block161 : walk 23 161 4 39 283430400 291110274 = true := by decide +kernel
  have block162 : walk 23 162 4 39 283430400 291110274 = true := by decide +kernel
  have block163 : walk 23 163 4 39 283430400 291110274 = true := by decide +kernel
  have block164 : walk 23 164 4 39 283430400 291110274 = true := by decide +kernel
  have block165 : walk 23 165 4 39 283430400 291110274 = true := by decide +kernel
  have block166 : walk 23 166 4 39 283430400 291110274 = true := by decide +kernel
  have block167 : walk 23 167 4 39 283430400 291110274 = true := by decide +kernel
  have block168 : walk 23 168 4 39 283430400 291110274 = true := by decide +kernel
  have block169 : walk 23 169 4 39 283430400 291110274 = true := by decide +kernel
  have block170 : walk 23 170 4 39 283430400 291110274 = true := by decide +kernel
  have block171 : walk 23 171 4 39 283430400 291110274 = true := by decide +kernel
  have block172 : walk 23 172 4 39 283430400 291110274 = true := by decide +kernel
  have block173 : walk 23 173 4 39 283430400 291110274 = true := by decide +kernel
  have block174 : walk 23 174 4 39 283430400 291110274 = true := by decide +kernel
  have block175 : walk 23 175 4 39 283430400 291110274 = true := by decide +kernel
  have block176 : walk 23 176 4 39 283430400 291110274 = true := by decide +kernel
  have block177 : walk 23 177 4 39 283430400 291110274 = true := by decide +kernel
  have block178 : walk 23 178 4 39 283430400 291110274 = true := by decide +kernel
  have block179 : walk 23 179 4 39 283430400 291110274 = true := by decide +kernel
  have block180 : walk 23 180 4 39 283430400 291110274 = true := by decide +kernel
  have block181 : walk 23 181 4 39 283430400 291110274 = true := by decide +kernel
  have block182 : walk 23 182 4 39 283430400 291110274 = true := by decide +kernel
  have block183 : walk 23 183 4 39 283430400 291110274 = true := by decide +kernel
  intro b hb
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
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74
  · exact block75
  · exact block76
  · exact block77
  · exact block78
  · exact block79
  · exact block80
  · exact block81
  · exact block82
  · exact block83
  · exact block84
  · exact block85
  · exact block86
  · exact block87
  · exact block88
  · exact block89
  · exact block90
  · exact block91
  · exact block92
  · exact block93
  · exact block94
  · exact block95
  · exact block96
  · exact block97
  · exact block98
  · exact block99
  · exact block100
  · exact block101
  · exact block102
  · exact block103
  · exact block104
  · exact block105
  · exact block106
  · exact block107
  · exact block108
  · exact block109
  · exact block110
  · exact block111
  · exact block112
  · exact block113
  · exact block114
  · exact block115
  · exact block116
  · exact block117
  · exact block118
  · exact block119
  · exact block120
  · exact block121
  · exact block122
  · exact block123
  · exact block124
  · exact block125
  · exact block126
  · exact block127
  · exact block128
  · exact block129
  · exact block130
  · exact block131
  · exact block132
  · exact block133
  · exact block134
  · exact block135
  · exact block136
  · exact block137
  · exact block138
  · exact block139
  · exact block140
  · exact block141
  · exact block142
  · exact block143
  · exact block144
  · exact block145
  · exact block146
  · exact block147
  · exact block148
  · exact block149
  · exact block150
  · exact block151
  · exact block152
  · exact block153
  · exact block154
  · exact block155
  · exact block156
  · exact block157
  · exact block158
  · exact block159
  · exact block160
  · exact block161
  · exact block162
  · exact block163
  · exact block164
  · exact block165
  · exact block166
  · exact block167
  · exact block168
  · exact block169
  · exact block170
  · exact block171
  · exact block172
  · exact block173
  · exact block174
  · exact block175
  · exact block176
  · exact block177
  · exact block178
  · exact block179
  · exact block180
  · exact block181
  · exact block182
  · exact block183

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert322 : ∀ b < 8, walk 1 b 4 39 8795199600 9024418494 = true := by
  have block0 : walk 1 0 4 39 8795199600 9024418494 = true := by decide +kernel
  have block1 : walk 1 1 4 39 8795199600 9024418494 = true := by decide +kernel
  have block2 : walk 1 2 4 39 8795199600 9024418494 = true := by decide +kernel
  have block3 : walk 1 3 4 39 8795199600 9024418494 = true := by decide +kernel
  have block4 : walk 1 4 4 39 8795199600 9024418494 = true := by decide +kernel
  have block5 : walk 1 5 4 39 8795199600 9024418494 = true := by decide +kernel
  have block6 : walk 1 6 4 39 8795199600 9024418494 = true := by decide +kernel
  have block7 : walk 1 7 4 39 8795199600 9024418494 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert421 : ∀ b < 88, walk 11 b 4 39 1984721376 2037771918 = true := by
  have block0 : walk 11 0 4 39 1984721376 2037771918 = true := by decide +kernel
  have block1 : walk 11 1 4 39 1984721376 2037771918 = true := by decide +kernel
  have block2 : walk 11 2 4 39 1984721376 2037771918 = true := by decide +kernel
  have block3 : walk 11 3 4 39 1984721376 2037771918 = true := by decide +kernel
  have block4 : walk 11 4 4 39 1984721376 2037771918 = true := by decide +kernel
  have block5 : walk 11 5 4 39 1984721376 2037771918 = true := by decide +kernel
  have block6 : walk 11 6 4 39 1984721376 2037771918 = true := by decide +kernel
  have block7 : walk 11 7 4 39 1984721376 2037771918 = true := by decide +kernel
  have block8 : walk 11 8 4 39 1984721376 2037771918 = true := by decide +kernel
  have block9 : walk 11 9 4 39 1984721376 2037771918 = true := by decide +kernel
  have block10 : walk 11 10 4 39 1984721376 2037771918 = true := by decide +kernel
  have block11 : walk 11 11 4 39 1984721376 2037771918 = true := by decide +kernel
  have block12 : walk 11 12 4 39 1984721376 2037771918 = true := by decide +kernel
  have block13 : walk 11 13 4 39 1984721376 2037771918 = true := by decide +kernel
  have block14 : walk 11 14 4 39 1984721376 2037771918 = true := by decide +kernel
  have block15 : walk 11 15 4 39 1984721376 2037771918 = true := by decide +kernel
  have block16 : walk 11 16 4 39 1984721376 2037771918 = true := by decide +kernel
  have block17 : walk 11 17 4 39 1984721376 2037771918 = true := by decide +kernel
  have block18 : walk 11 18 4 39 1984721376 2037771918 = true := by decide +kernel
  have block19 : walk 11 19 4 39 1984721376 2037771918 = true := by decide +kernel
  have block20 : walk 11 20 4 39 1984721376 2037771918 = true := by decide +kernel
  have block21 : walk 11 21 4 39 1984721376 2037771918 = true := by decide +kernel
  have block22 : walk 11 22 4 39 1984721376 2037771918 = true := by decide +kernel
  have block23 : walk 11 23 4 39 1984721376 2037771918 = true := by decide +kernel
  have block24 : walk 11 24 4 39 1984721376 2037771918 = true := by decide +kernel
  have block25 : walk 11 25 4 39 1984721376 2037771918 = true := by decide +kernel
  have block26 : walk 11 26 4 39 1984721376 2037771918 = true := by decide +kernel
  have block27 : walk 11 27 4 39 1984721376 2037771918 = true := by decide +kernel
  have block28 : walk 11 28 4 39 1984721376 2037771918 = true := by decide +kernel
  have block29 : walk 11 29 4 39 1984721376 2037771918 = true := by decide +kernel
  have block30 : walk 11 30 4 39 1984721376 2037771918 = true := by decide +kernel
  have block31 : walk 11 31 4 39 1984721376 2037771918 = true := by decide +kernel
  have block32 : walk 11 32 4 39 1984721376 2037771918 = true := by decide +kernel
  have block33 : walk 11 33 4 39 1984721376 2037771918 = true := by decide +kernel
  have block34 : walk 11 34 4 39 1984721376 2037771918 = true := by decide +kernel
  have block35 : walk 11 35 4 39 1984721376 2037771918 = true := by decide +kernel
  have block36 : walk 11 36 4 39 1984721376 2037771918 = true := by decide +kernel
  have block37 : walk 11 37 4 39 1984721376 2037771918 = true := by decide +kernel
  have block38 : walk 11 38 4 39 1984721376 2037771918 = true := by decide +kernel
  have block39 : walk 11 39 4 39 1984721376 2037771918 = true := by decide +kernel
  have block40 : walk 11 40 4 39 1984721376 2037771918 = true := by decide +kernel
  have block41 : walk 11 41 4 39 1984721376 2037771918 = true := by decide +kernel
  have block42 : walk 11 42 4 39 1984721376 2037771918 = true := by decide +kernel
  have block43 : walk 11 43 4 39 1984721376 2037771918 = true := by decide +kernel
  have block44 : walk 11 44 4 39 1984721376 2037771918 = true := by decide +kernel
  have block45 : walk 11 45 4 39 1984721376 2037771918 = true := by decide +kernel
  have block46 : walk 11 46 4 39 1984721376 2037771918 = true := by decide +kernel
  have block47 : walk 11 47 4 39 1984721376 2037771918 = true := by decide +kernel
  have block48 : walk 11 48 4 39 1984721376 2037771918 = true := by decide +kernel
  have block49 : walk 11 49 4 39 1984721376 2037771918 = true := by decide +kernel
  have block50 : walk 11 50 4 39 1984721376 2037771918 = true := by decide +kernel
  have block51 : walk 11 51 4 39 1984721376 2037771918 = true := by decide +kernel
  have block52 : walk 11 52 4 39 1984721376 2037771918 = true := by decide +kernel
  have block53 : walk 11 53 4 39 1984721376 2037771918 = true := by decide +kernel
  have block54 : walk 11 54 4 39 1984721376 2037771918 = true := by decide +kernel
  have block55 : walk 11 55 4 39 1984721376 2037771918 = true := by decide +kernel
  have block56 : walk 11 56 4 39 1984721376 2037771918 = true := by decide +kernel
  have block57 : walk 11 57 4 39 1984721376 2037771918 = true := by decide +kernel
  have block58 : walk 11 58 4 39 1984721376 2037771918 = true := by decide +kernel
  have block59 : walk 11 59 4 39 1984721376 2037771918 = true := by decide +kernel
  have block60 : walk 11 60 4 39 1984721376 2037771918 = true := by decide +kernel
  have block61 : walk 11 61 4 39 1984721376 2037771918 = true := by decide +kernel
  have block62 : walk 11 62 4 39 1984721376 2037771918 = true := by decide +kernel
  have block63 : walk 11 63 4 39 1984721376 2037771918 = true := by decide +kernel
  have block64 : walk 11 64 4 39 1984721376 2037771918 = true := by decide +kernel
  have block65 : walk 11 65 4 39 1984721376 2037771918 = true := by decide +kernel
  have block66 : walk 11 66 4 39 1984721376 2037771918 = true := by decide +kernel
  have block67 : walk 11 67 4 39 1984721376 2037771918 = true := by decide +kernel
  have block68 : walk 11 68 4 39 1984721376 2037771918 = true := by decide +kernel
  have block69 : walk 11 69 4 39 1984721376 2037771918 = true := by decide +kernel
  have block70 : walk 11 70 4 39 1984721376 2037771918 = true := by decide +kernel
  have block71 : walk 11 71 4 39 1984721376 2037771918 = true := by decide +kernel
  have block72 : walk 11 72 4 39 1984721376 2037771918 = true := by decide +kernel
  have block73 : walk 11 73 4 39 1984721376 2037771918 = true := by decide +kernel
  have block74 : walk 11 74 4 39 1984721376 2037771918 = true := by decide +kernel
  have block75 : walk 11 75 4 39 1984721376 2037771918 = true := by decide +kernel
  have block76 : walk 11 76 4 39 1984721376 2037771918 = true := by decide +kernel
  have block77 : walk 11 77 4 39 1984721376 2037771918 = true := by decide +kernel
  have block78 : walk 11 78 4 39 1984721376 2037771918 = true := by decide +kernel
  have block79 : walk 11 79 4 39 1984721376 2037771918 = true := by decide +kernel
  have block80 : walk 11 80 4 39 1984721376 2037771918 = true := by decide +kernel
  have block81 : walk 11 81 4 39 1984721376 2037771918 = true := by decide +kernel
  have block82 : walk 11 82 4 39 1984721376 2037771918 = true := by decide +kernel
  have block83 : walk 11 83 4 39 1984721376 2037771918 = true := by decide +kernel
  have block84 : walk 11 84 4 39 1984721376 2037771918 = true := by decide +kernel
  have block85 : walk 11 85 4 39 1984721376 2037771918 = true := by decide +kernel
  have block86 : walk 11 86 4 39 1984721376 2037771918 = true := by decide +kernel
  have block87 : walk 11 87 4 39 1984721376 2037771918 = true := by decide +kernel
  intro b hb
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
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74
  · exact block75
  · exact block76
  · exact block77
  · exact block78
  · exact block79
  · exact block80
  · exact block81
  · exact block82
  · exact block83
  · exact block84
  · exact block85
  · exact block86
  · exact block87

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert521 : ∀ b < 8, walk 1 b 4 39 13893758208 14264403426 = true := by
  have block0 : walk 1 0 4 39 13893758208 14264403426 = true := by decide +kernel
  have block1 : walk 1 1 4 39 13893758208 14264403426 = true := by decide +kernel
  have block2 : walk 1 2 4 39 13893758208 14264403426 = true := by decide +kernel
  have block3 : walk 1 3 4 39 13893758208 14264403426 = true := by decide +kernel
  have block4 : walk 1 4 4 39 13893758208 14264403426 = true := by decide +kernel
  have block5 : walk 1 5 4 39 13893758208 14264403426 = true := by decide +kernel
  have block6 : walk 1 6 4 39 13893758208 14264403426 = true := by decide +kernel
  have block7 : walk 1 7 4 39 13893758208 14264403426 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7

set_option maxHeartbeats 4000000 in
private lemma finish {f i j u p q r s t k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 41 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 81*7^f*13^i*31^j*p^u*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (81*7^f*13^i*31^j*p^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (81*7^f*13^i*31^j*p^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have p0 := pp.pos
  have q0 := qp.pos
  have r0 := rp.pos
  have s0 := sp.pos
  have t0 := tp.pos
  have pos : 0 < 81*7^f*13^i*31^j*p^u*q^k*r^l*s^m*t^o := by positivity
  have dv {g v w : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) :
      81*7^g*13^v*31^w*p^1*q*r*s*t ∣ 81*7^f*13^i*31^j*p^u*q^k*r^l*s^m*t^o := by
    have one {a b : ℕ} (h : 0 < b) : a ∣ a^b := by simpa using Nat.pow_dvd_pow a (show 1 ≤ b from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 81)
        (Nat.pow_dvd_pow 7 hg)) (Nat.pow_dvd_pow 13 hv)) (Nat.pow_dvd_pow 31 hw))
        (Nat.pow_dvd_pow p hu)) (one hk)) (one hl)) (one hm)) (one ho)
  have sub {g v w : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) :
      121*weight 7 g*weight 13 v*weight 31 w*(p+1)*(q+1)*(r+1)*(s+1) <
        2*(81*7^g*13^v*31^w)*p*q*r*s := by
    have z := prefix3 pp qp rp sp (by omega) (by omega) (by omega) (by omega) (by omega)
      pos prim (dv hg hv hw)
    simpa only [weight,Nat.reduceAdd,pow_one,add_comm 1,← mul_assoc,show 2*81 = 162 by decide] using z
  have fits {g v w : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) :
      81*7^g*13^v*31^w*p*q*r*s*t < 10^21 := by
    simpa only [pow_one] using lt_of_le_of_lt (Nat.le_of_dvd pos (dv hg hv hw)) size
  by_cases big : 8 ≤ i
  · exact forbid (S := 27373747712256) (B := 14338098883017) (L := 84) pp qp rp sp pq qr rs st
      (sub (v := 8) (w := 1) (g := 1) (by omega) (by omega) (by omega))
      (fits (v := 8) (w := 1) (g := 1) (by omega) (by omega) (by omega)) (by decide) (by decide)
  by_cases h : i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7
  · refine general pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho (K := 14)
      (by decide) ?_ ?_ ?_ size hw prim
    · rw [← mul_assoc,← mul_assoc]
      iterate 2 apply dvd_mul_of_dvd_left
      rw [← mul_assoc]
      exact Nat.mul_dvd_mul (dvd_mul_right 2 81) (dvd_pow_self 7 (by omega))
    · apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      rcases h with rfl|rfl|rfl|rfl <;> decide
    · intro x hx xb dv n r
      omega
  by_cases bigf : 6 ≤ f
  · exact forbid (S := 97257016032) (B := 49925411991) (L := 149) pp qp rp sp pq qr rs st
      (sub (v := 2) (w := 1) (g := 6) (by omega) (by omega) (by omega))
      (fits (v := 2) (w := 1) (g := 6) (by omega) (by omega) (by omega)) (by decide) (by decide)
  by_cases bigj : 5 ≤ j
  · exact forbid (S := 5240531729664) (B := 2743331136273) (L := 85) pp qp rp sp pq qr rs st
      (sub (v := 2) (w := 5) (g := 1) (by omega) (by omega) (by omega))
      (fits (v := 2) (w := 5) (g := 1) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have spec := cases31 hf (by omega) (by omega : 2 ≤ i) (by omega) hj (by omega)
  let F := 81*7^f*13^i*31^j
  let S := 121*weight 7 f*weight 13 i*weight 31 j
  have sub₁ : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*F*p*q*r*s := sub le_rfl le_rfl le_rfl
  have fit₁ : F*p*q*r*s*t < 10^21 := fits le_rfl le_rfl le_rfl
  have lt : S < 2*F := drop (drop (drop (drop sub₁)))
  let L := 4*S/(2*F-S)
  have coef : (2*F-S)*L ≤ 4*S := Nat.mul_div_le _ _
  have b := volume pp qp rp sp pq qr rs st sub₁ coef
  have fit₂ : F*L^5 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left F b.2)
    (by simpa only [mul_assoc] using fit₁)
  obtain ⟨wide,cs⟩ := spec lt fit₂
  refine general pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho wide
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) ?_ size hw prim
  intro x hx xb dx nt nf n4 n8 n10 n16 eq
  rcases cs with h14|h18|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩
  · rw [h14] at dx
    omega
  · exact (lt_irrefl 18) (lt_of_lt_of_le h18 ((Nat.le_of_dvd hx dx).trans (by omega)))
  · rw [he] at dx
    exact exceptional (d := 17) (S := 5668608) (F := 2970513) (L := 83) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert121 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 3) (S := 175903992) (F := 92085903) (L := 85) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert122 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 1) (S := 169049404920) (F := 88494552783) (L := 85) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert124 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 7) (S := 958428416) (F := 502016697) (L := 84) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert141 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 1) (S := 29741231784) (F := 15562517607) (L := 85) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert142 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 1) (S := 161974835968) (F := 84840821793) (L := 84) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert161 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 23) (S := 40388832) (F := 20793591) (L := 134) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert221 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 3) (S := 6828802464) (F := 3514116879) (L := 136) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert241 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 23) (S := 283430400) (F := 145555137) (L := 147) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert321 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 1) (S := 8795199600) (F := 4512209247) (L := 153) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert322 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 11) (S := 1984721376) (F := 1018885959) (L := 149) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert421 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 1) (S := 13893758208) (F := 7132201713) (L := 149) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert521 x (by omega) eq

end Five31

open Five31 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  rintro xs ys ⟨hxs,hys,hlen⟩ _
  obtain ⟨⟨p,u⟩,ys₄,rfl,h₄⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,k⟩,⟨r,l⟩,⟨s,m⟩,⟨t,o⟩,rfl⟩ := List.length_eq_four.mp h₄
  simp only [List.foldr,and_true] at hys
  obtain ⟨hp,_,pp,_,hu,pq,_,qp,_,hk,qr,_,rp,_,hl,rs,_,sp,_,hm,st,_,tp,_,ho⟩ := hys
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,f⟩,_,⟨_,rfl,hf,_⟩,
    ⟨⟨y,i⟩,_,⟨_,rfl,hi,_⟩,⟨⟨z,j⟩,_,⟨_,rfl,hj,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 4 = ew := hw trivial
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc]
  have gap : 41 ≤ p := by
    by_contra! h
    interval_cases p <;> revert pp <;> decide
  exact finish pp qp rp sp tp gap pq qr rs st hf hi hj hu hk hl hm ho
