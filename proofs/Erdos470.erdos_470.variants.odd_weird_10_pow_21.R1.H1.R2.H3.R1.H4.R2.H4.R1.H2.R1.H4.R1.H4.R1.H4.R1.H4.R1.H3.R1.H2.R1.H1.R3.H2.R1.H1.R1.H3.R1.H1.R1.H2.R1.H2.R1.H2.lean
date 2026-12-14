import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Credit: @para1lel
/-! The deficient prefix through the penultimate prime gives a harmonic
   mean bound on the last four primes. For a squared 47, use a second
   bound on just the last three to exclude repeated large primes, then
   work modulo 27. With 13 to the fourth power, factor the equation in
   the final pair of primes. All other possible prefixes have their
   excess in a lifted divisor-sum interval or among 12 and 14. -/
namespace Fixed47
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
    (hk : 6 ≤ K) (two : K ∣ 2*F) (multiple : K ∣ sigma 1 F) (tp : t.Prime) (fresh : ¬t ∣ F) (ht : 31 ≤ t) (ho : 0 < o)
    (room : 14 ≤ K ∨ 5*(3*t+19) ≤ 4*F)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 →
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
  exact exclude x (by omega) (by omega) g h₁ h₂ (by rw [← mul_assoc]; exact eq)

private lemma regular {F q r s t k l m o K : ℕ} (seed : Span 19 F) (dv : 7371 ∣ F)
    (large : 4916457 ≤ F) (hk₀ : 6 ≤ K) (two : K ∣ 2*F) (multiple : K ∣ sigma 1 F)
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (fq : ¬q ∣ F) (fr : ¬r ∣ F) (fs : ¬s ∣ F) (ft : ¬t ∣ F)
    (hq : 31 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (room : 14 ≤ K ∨ 111 ≤ q)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 →
       sigma 1 F*weight q k*weight r l*weight s m*weight t o =
       2*(F*q^k*r^l*s^m*t^o)+x → False)
    (size : F*q^k*r^l*s^m*t^o < 10^21) (hw : Nat.Weird (F*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (F*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have u : s < 500000 := by
    by_contra! hs
    have z := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul large
      (hq.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 33 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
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
      (h.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 111 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      ((by omega : 111 ≤ s).trans (Nat.le_self_pow hm.ne' _))
    have u := lt_of_le_of_lt (Nat.mul_le_mul lo (Nat.le_self_pow ho.ne' _)) size
    omega
  · rw [sigma_step sp fs',sigma_step rp fq',sigma_step qp fq]
    exact fun x b c d e f h => exclude x b c d e f h.symm

private lemma start {i : ℕ} (hi : 1 ≤ i) : Span 19 (567*13^i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,pow_one,← mul_assoc]
  exact repeat_power seed (by decide) (by decide) (by decide) (by decide) digit _

private lemma sigBase {f i j p u : ℕ} (pp : p.Prime) (hp : 25 ≤ p) :
    sigma 1 (81*7^f*13^i*23^j*p^u) = 121*weight 7 f*weight 13 i*weight 23 j*weight p u := by
  have free {d : ℕ} (dp : d.Prime) (dh : 7 ≤ d) : ¬ d ∣ 81 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (dp.dvd_of_dvd_pow (show d ∣ 3^4 from h))
  have fp : ¬p ∣ 81*7^f*13^i*23^j := prime_step pp (prime_step pp
    (prime_step pp (free pp (by omega)) (by decide) (by omega)) (by decide) (by omega)) (by decide) (by omega)
  have f23 : ¬23 ∣ 81*7^f*13^i := prime_step (by decide : Nat.Prime 23)
    (prime_step (by decide : Nat.Prime 23) (by decide : ¬23 ∣ 81) (by decide) (by decide)) (by decide) (by decide)
  have f13 : ¬13 ∣ 81*7^f := prime_step (by decide : Nat.Prime 13) (by decide) (by decide) (by decide)
  have sg : sigma 1 81 = 121 := by
    rw [show 81 = 3^4 by decide,sigma_one_apply_prime_pow Nat.prime_three]
    decide
  rw [sigma_step pp fp,sigma_step (by decide : Nat.Prime 23) f23,
    sigma_step (by decide : Nat.Prime 13) f13,sigma_step (by decide : Nat.Prime 7) (by decide),sg]

private lemma pref {n f i j p u a b c d : ℕ} (pp : p.Prime) (hp : 25 ≤ p)
    (pos : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (dv : 81*7^f*13^i*23^j*p^u*a*b*c*d ∣ n) (qa : 1 < a) :
    121*weight 7 f*weight 13 i*weight 23 j*weight p u < 162*7^f*13^i*23^j*p^u := by
  have p0 := pp.pos
  have sub := proper_bound (f := 81*7^f*13^i*23^j*p^u) pos prim (by positivity) qa
    ((Nat.dvd_mul_right _ b).trans ((Nat.dvd_mul_right _ c).trans ((Nat.dvd_mul_right _ d).trans dv)))
  rw [sigBase pp hp] at sub
  simpa only [← mul_assoc,show 2*81 = 162 by decide] using sub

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

private lemma amgm3 (a b c : ℕ) (pos : 0 < a+b+c) : 3^3*(a*b*c) ≤ (a+b+c)^3 := by
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4^4) pos)
  calc
    _ = 4^4*(3*a*(3*b)*(3*c)*(a+b+c)) := by ring
    _ ≤ _ := (amgm4 (3*a) (3*b) (3*c) (a+b+c)).trans (le_of_eq (by ring))

private lemma cube {q r s L : ℕ} (qp : 0 < q) (rp : 0 < r) (sp : 0 < s)
    (hd : L*(q*r+q*s+r*s) < 3*(q*r*s)) :
    L^3 ≤ q*r*s := by
  let A := q*r+q*s+r*s
  let V := q*r*s
  have pos : 0 < V := Nat.mul_pos (Nat.mul_pos qp rp) sp
  have h : L*A < 3*V := hd
  have apos : 0 < A := Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos qp rp) _) _
  have ha : 3^3*V^2 ≤ A^3 := by
    have v := amgm3 (q*r) (q*s) (r*s) apos
    simpa only [V,A,sq,mul_assoc,mul_left_comm,mul_comm] using v
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3^3) (pow_pos pos 2))
  calc
    _ = L^3*(3^3*V^2) := by unfold V; ring
    _ ≤ L^3*A^3 := Nat.mul_le_mul_left _ ha
    _ = (L*A)^3 := by ring
    _ ≤ (3*V)^3 := Nat.pow_le_pow_left h.le _
    _ = _ := by unfold V; ring

private lemma prefix3 {n a b c d f i j u p : ℕ} (pp : p.Prime)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hp : 25 ≤ p) (ha : p < a) (ab : a < b) (bc : b < c) (cd : c < d)
    (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (dv : 81*7^f*13^i*23^j*p^u*a*b*c*d ∣ n) :
    121*weight 7 f*weight 13 i*weight 23 j*weight p u*(a+1)*(b+1)*(c+1) <
      162*7^f*13^i*23^j*p^u*a*b*c := by
  let F := 81*7^f*13^i*23^j*p^u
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

private lemma volume {a b c d F S L : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (sub : S*(a+1)*(b+1)*(c+1) < 2*F*a*b*c) (lp : 0 < L) (coeff : L*(2*F) ≤ (L+3)*S) :
    L^4 ≤ a*b*c*d := by
  have prod : L*(a*b+a*c+b*c) < 3*(a*b*c) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le S)
    have lo : S*(a*b*c+(a*b+a*c+b*c)) < 2*F*(a*b*c) := by
      nlinarith only [sub,Nat.zero_le S,Nat.zero_le (S*a),Nat.zero_le (S*b),Nat.zero_le (S*c)]
    nlinarith only [Nat.mul_lt_mul_of_pos_left lo lp,Nat.mul_le_mul_right (a*b*c) coeff]
  have cub := cube pa.pos pb.pos pc.pos prod
  have dd : L ≤ d := by
    have up := Nat.mul_le_mul (Nat.mul_le_mul (ab.trans (bc.trans cd)).le (bc.trans cd).le) cd.le
    by_contra! h
    have hl := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
    rw [show d^3 = d*d*d by ring] at hl
    exact hl.not_ge (cub.trans up)
  rw [pow_succ]
  exact Nat.mul_le_mul cub dd

private lemma excessVolume {a b c d F S L : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (sub : S*(a+1)*(b+1)*(c+1) < 2*F*a*b*c) (fit : F*a*b*c*d < 10^21)
    (lp : 0 < L) (coeff : L*(2*F) ≤ (L+3)*S) (limit : 10^21 ≤ F*L^4) : False := by
  have low := volume pa pb pc ab bc cd sub lp coeff
  apply not_le_of_gt fit
  simpa only [mul_assoc] using limit.trans (Nat.mul_le_mul_left F low)

private lemma smallDigit (t : ℕ) : ∃ d ≤ 31, d%7 = t%7 ∧ Rep 81 d := by
  let ds : List ℕ := [1,3,9]
  have cert : ∀ i : Fin 7, ∃ v : Fin 32, v.val%7 = i.val ∧ reachable ds v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%7,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 81 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

set_option maxHeartbeats 1000000 in
private lemma general {f i j u q r s t k l m o K : ℕ}
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hq : 49 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (shape : f = 1 ∨ f = 2 ∧ i = 1)
    (wide : 14 ≤ K) (two : K ∣ 2*(81*7^f*13^i*23^j*47^u))
    (multiple : K ∣ 121*weight 7 f*weight 13 i*weight 23 j*weight 47 u)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 →
      121*weight 7 f*weight 13 i*weight 23 j*weight 47 u*weight q k*weight r l*weight s m*weight t o =
       2*(81*7^f*13^i*23^j*47^u*q^k*r^l*s^m*t^o)+x → False)
    (size : 81*7^f*13^i*23^j*47^u*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (81*7^f*13^i*23^j*47^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (81*7^f*13^i*23^j*47^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have initial : Span 19 (81*7^f*13^i) := by
    rcases shape with rfl | ⟨rfl,rfl⟩
    · exact start hi
    exact repeat_power (p := 7) seed (by decide) (by decide) (by decide) (by decide) smallDigit 1
  have d₁ : 7371 ∣ 81*7^f*13^i := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (dvd_refl 81) (Nat.pow_dvd_pow 7 hf)) (Nat.pow_dvd_pow 13 hi)
  have d₂ := dvd_mul_of_dvd_left d₁ (23^j)
  have d₃ := dvd_mul_of_dvd_left d₂ (47^u)
  have lo := Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.le_self_pow (show 0 < f from hf).ne' 7))
    (Nat.le_self_pow (show 0 < i from hi).ne' 13)
  have mid := Nat.mul_le_mul lo (Nat.le_self_pow (show 0 < j from hj).ne' 23)
  have large := Nat.mul_le_mul mid (Nat.le_self_pow hu.ne' 47)
  have free {p : ℕ} (pp : p.Prime) (hp : 23 ≤ p) : ¬p ∣ 81*7^f*13^i := by
    apply prime_step pp _ (by decide) (by omega)
    apply prime_step pp _ (by decide) (by omega)
    exact fun he => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega)
      (pp.dvd_of_dvd_pow (show p ∣ 3^4 from he))
  have f23 := free (by decide : Nat.Prime 23) le_rfl
  have f47 : ¬47 ∣ 81*7^f*13^i*23^j := prime_step (by decide) (free (by decide) (by decide)) (by decide) (by decide)
  have next {p : ℕ} (pp : p.Prime) (hp : 49 ≤ p) : ¬p ∣ 81*7^f*13^i*23^j*47^u :=
    prime_step pp (prime_step pp (free pp (by omega)) (by decide) (by omega)) (by decide) (by omega)
  have w₁ := grow initial d₁ (by decide) f23 (by omega) j
  have w₂ := grow w₁ d₂ (by decide) f47 (by omega) u
  have eq := sigBase (f := f) (i := i) (j := j) (u := u) (by decide : Nat.Prime 47) (by decide)
  refine regular w₂ d₃ (by omega) (by omega : 6 ≤ K) two (by rw [eq]; exact multiple) qp rp sp tp
    (next qp (by omega)) (next rp (by omega)) (next sp (by omega)) (next tp (by omega))
    (by omega) qr rs st hk hl hm ho (Or.inl wide) ?_ size hw prim
  rw [eq]
  exact exclude

private lemma drop {a b p : ℕ} (h : a*(p+1) < b*p) : a < b := by
  by_contra! z
  exact h.not_ge (Nat.mul_le_mul z (by omega))

private def allowed (S G a : ℕ) : Bool :=
  Nat.gcd a (Nat.factorial 66) == 1 && Nat.gcd (a+1) G == 1 && S*(a+1)%27 != 0

/- Both possible excesses are checked in one pass by multiplying the two
   constants from the factorization in the last two primes. -/
private def testThird (V A T C : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => decide (2*T ≤ A*c ∨ 10^21 ≤ V*c^2) || (C % (A*c-T) != 0 && testThird V A T C cs)

private def testSecond (F S a : ℕ) : List ℕ → Bool
  | [] => true
  | b::bs =>
    let T := S*(a+1)*(b+1)
    let A := (2*F)*a*b-T
    decide (10^21 ≤ F*a*b^3) ||
      ((decide (b ≤ a) || testThird (F*a*b) A T ((T*T+A*(T-6))*(T*T+A*(T-18))) bs) && testSecond F S a bs)

private def first (F S G : ℕ) (cs : List ℕ) : ℕ → ℕ → Bool
  | 0,z => !allowed S G (2*z+1) || testSecond F S (2*z+1) cs
  | k+1,z => first F S G cs k z && first F S G cs k (z+2^k)

private lemma third_sound {V A T C c : ℕ} {cs : List ℕ} (sorted : cs.Pairwise (· < ·))
    (ok : testThird V A T C cs = true) (mem : c ∈ cs) (hi : A*c < 2*T)
    (size : V*c^2 < 10^21) : ¬ (A*c-T) ∣ C := by
  induction cs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ c := by
      rcases List.mem_cons.mp mem with rfl | h
      · omega
      · exact (hx c h).le
    have hy := Nat.mul_le_mul_left A le
    have hv := Nat.mul_le_mul_left V (Nat.pow_le_pow_left le 2)
    simp only [testThird,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mem with rfl | hm
    · simpa [Nat.dvd_iff_mod_eq_zero] using h
    · exact ih hs ht hm

private lemma second_sound {F S a b c A T : ℕ} {bs : List ℕ} (sorted : bs.Pairwise (· < ·))
    (ok : testSecond F S a bs = true) (mb : b ∈ bs) (mc : c ∈ bs) (ab : a < b) (bc : b < c)
    (bound : F*a*b^3 < 10^21) (tdef : T = S*(a+1)*(b+1))
    (adef : A = (2*F)*a*b-T) (hi : A*c < 2*T)
    (size : F*a*b*c^2 < 10^21) : ¬ (A*c-T) ∣ (T*T+A*(T-6))*(T*T+A*(T-18)) := by
  induction bs with
  | nil => simp at mb
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ b := by
      rcases List.mem_cons.mp mb with rfl | h
      · omega
      · exact (hx b h).le
    have hy := Nat.mul_le_mul_left (F*a) (Nat.pow_le_pow_left le 3)
    have mc' : c ∈ xs := (List.mem_cons.mp mc).resolve_left (by omega)
    simp only [testSecond,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mb with rfl | hm
    · apply third_sound hs _ mc' hi size
      rw [adef,tdef]
      exact h.resolve_left (by omega)
    · exact ih hs ht hm mc'

private lemma first_sound {cs : List ℕ} {F S G k z w : ℕ} (ok : first F S G cs k z = true) (lo : z ≤ w) (hi : w < z+2^k)
    (good : allowed S G (2*w+1) = true) : testSecond F S (2*w+1) cs = true := by
  induction k generalizing z with
  | zero =>
    have : w = z := by simp at hi; omega
    subst w
    simpa only [first,good,Bool.not_true,Bool.false_or] using ok
  | succ k ih =>
    rw [first,Bool.and_eq_true] at ok
    rw [pow_succ] at hi
    rcases lt_or_ge w (z+2^k) with h|h
    · exact ih ok.1 lo h
    · exact ih ok.2 h (by omega)

set_option maxHeartbeats 3000000 in
private lemma exclude {F S G k z m n a b c d x : ℕ} {cs : List ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (ha : 67 ≤ a)
    (lo : z ≤ a/2) (hi : a/2 < z+2^k) (ab : a < b) (bc : b < c) (cd : c < d)
    (lb : 2*m+1 ≤ b) (uc : c < 2*(m+n)+1) (lf : 27 ∣ F) (ls : 18 < S)
    (gf : G ∣ F) (cop : Nat.Coprime G 18) (bound : F*a*b*c*d < 10^21)
    (hx : x = 6 ∨ x = 18) (h₀ : S*(a+1)*(b+1)*(c+1)*(d+1) = 2*(F*a*b*c*d)+x)
    (list : cs = (List.range' (2*m+1) n 2).filter (allowed S G))
    (cert : first F S G cs k z = true) : False := by
  let M := S*(a+1)*(b+1)*(c+1)*(d+1)
  have good {p : ℕ} (pp : p.Prime) (ph : 67 ≤ p) (div : S*(p+1) ∣ M) :
      p = 2*(p/2)+1 ∧ allowed S G p = true := by
    have odd := pp.eq_two_or_odd
    have hp : Nat.gcd p (Nat.factorial 66) = 1 :=
      pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
    have hd := Nat.gcd_dvd_right (p+1) G
    have h₁ := ((Nat.gcd_dvd_left (p+1) G).trans (Nat.dvd_mul_left _ S)).trans div
    have h₂ : G ∣ 2*(F*a*b*c*d) := by
      apply dvd_mul_of_dvd_right
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left gf _) _) _) _
    have eq : M = 2*(F*a*b*c*d)+x := h₀
    rw [eq,Nat.dvd_add_right (hd.trans h₂)] at h₁
    have h₃ : Nat.gcd (p+1) G ∣ 1 := by
      exact (Nat.dvd_gcd hd (h₁.trans (show x ∣ 18 by rcases hx with rfl|rfl <;> decide))).trans
        (dvd_of_eq cop.gcd_eq_one)
    have h₄ : S*(p+1)%27 ≠ 0 := by
      intro h
      have ho := (Nat.dvd_of_mod_eq_zero h).trans div
      have hu : 27 ∣ 2*(F*a*b*c*d) := by
        apply dvd_mul_of_dvd_right
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left lf _) _) _) _
      omega
    exact ⟨by omega,by simp [allowed,hp,Nat.eq_one_of_dvd_one h₃,h₄]⟩
  obtain ⟨ra,ga⟩ := good pa ha (by exact ⟨(b+1)*(c+1)*(d+1),by unfold M; ring⟩)
  obtain ⟨rb,gb⟩ := good pb (by omega) (by exact ⟨(a+1)*(c+1)*(d+1),by unfold M; ring⟩)
  obtain ⟨rc,gc⟩ := good pc (by omega) (by exact ⟨(a+1)*(b+1)*(d+1),by unfold M; ring⟩)
  have sorted : cs.Pairwise (· < ·) := by
    rw [list]
    exact List.Pairwise.filter _ (List.pairwise_lt_range' 2)
  have candidate {y : ℕ} (hy : 2*m+1 ≤ y) (hu : y < 2*(m+n)+1)
      (res : y = 2*(y/2)+1) (ok : allowed S G y = true) : y ∈ cs := by
    rw [list,List.mem_filter,List.mem_range']
    exact ⟨⟨y/2-m,by omega,by omega⟩,ok⟩
  have mb := candidate lb (by omega) rb gb
  have mc := candidate (by omega) uc rc gc
  have ok := first_sound (w := a/2) cert lo hi (by rwa [← ra])
  rw [← ra] at ok
  have bh : F*a*b^3 < 10^21 := by
    rw [pow_succ,pow_two,← mul_assoc,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ bc.le) (bc.trans cd).le) bound
  let T := S*(a+1)*(b+1)
  let A := (2*F)*a*b-T
  have hT : x < T := by
    unfold T
    exact lt_of_lt_of_le (lt_of_le_of_lt (by omega : x ≤ 18) ls)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hA : A+T = (2*F)*a*b := by
    apply Nat.sub_add_cancel
    change T*(c+1)*(d+1) = _ at h₀
    by_contra! big
    nlinarith only [h₀,hT,Nat.mul_le_mul_right d (Nat.mul_le_mul_right c big.le),
      Nat.zero_le (T*c),Nat.zero_le (T*d)]
  have exc : A*c*d + x = T*(c+d+1) := by
    change T*(c+1)*(d+1) = _ at h₀
    nlinarith only [h₀,congrArg (fun x => x*c*d) hA]
  have hi : A*c < 2*T := by
    by_contra! hn
    nlinarith only [exc,show 0 < x by omega,Nat.mul_le_mul_right d hn,Nat.mul_le_mul_left T cd]
  have lt : T < A*c := by
    by_contra! hn
    nlinarith only [exc,hT,Nat.mul_le_mul_right d hn,Nat.zero_le (T*c)]
  have lt' := lt.trans_le (Nat.mul_le_mul_left A cd.le)
  have size : F*a*b*c^2 < 10^21 := by
    rw [pow_two,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ cd.le) bound
  have div : A*c-T ∣ T*T+A*(T-x) := by
    refine ⟨A*d-T,?_⟩
    have h₁ := congrArg (fun x => x * (A*d-T)) (Nat.sub_add_cancel lt.le)
    have h₂ := congrArg (fun x => x * (A*c)) (Nat.sub_add_cancel lt'.le)
    have h₃ := congrArg (fun x => x * T) (Nat.sub_add_cancel lt'.le)
    have h₄ := congrArg (fun x => x * A) (Nat.sub_add_cancel hT.le)
    nlinarith only [h₁,h₂,h₃,h₄,congrArg (fun x => x*A) exc]
  apply second_sound (T := T) (A := A) sorted ok mb mc ab bc bh rfl rfl hi size
  rcases hx with rfl | rfl
  · exact dvd_mul_of_dvd_left div _
  · exact dvd_mul_of_dvd_right div _

private lemma combine {F S G k z : ℕ} {cs : List ℕ} (left : first F S G cs k z = true)
    (right : first F S G cs k (z+2^k) = true) : first F S G cs (k+1) z = true := by
  rw [first,left,right]; rfl

private def candidates47 : List ℕ :=
  [151,157,163,193,199,211,241,271,277,283,313,331,373,379,
    397,409,421,439,457,463,487,499,523,541,547,577,607,613,
    619,631,661,673,691,709,733,739,757,787,823,829,859,877,
    907,967,991,997,1009,1051,1069,1087,1093,1123,1129,1153,1171,1201,
    1213,1237,1249,1279,1291,1297,1303,1321,1327,1381,1423,1447,1453,1459,
    1489,1531,1543,1549,1579,1621,1627,1657,1669,1699,1723,1753,1759,1783,
    1789,1801,1831,1867,1873,1933,1951,1993,1999,2011,2017,2083,2089,2137,
    2143,2179,2203,2221,2251,2269,2293,2311,2341,2347,2371,2377,2383,2389,
    2467,2473]

set_option maxHeartbeats 6000000 in
private lemma list47 :
    candidates47 = (List.range' (2*68+1) 1182 2).filter (allowed 34503422976 98371) := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 90000000 in
private lemma rows47 : first 17505808047 34503422976 98371 candidates47 8 34 = true := by
  have h34 : first 17505808047 34503422976 98371 candidates47 3 34 = true := by decide +kernel
  have h42 : first 17505808047 34503422976 98371 candidates47 3 42 = true := by decide +kernel
  have h50 : first 17505808047 34503422976 98371 candidates47 3 50 = true := by decide +kernel
  have h58 : first 17505808047 34503422976 98371 candidates47 3 58 = true := by decide +kernel
  have h66 : first 17505808047 34503422976 98371 candidates47 3 66 = true := by decide +kernel
  have h74 : first 17505808047 34503422976 98371 candidates47 3 74 = true := by decide +kernel
  have h82 : first 17505808047 34503422976 98371 candidates47 3 82 = true := by decide +kernel
  have h90 : first 17505808047 34503422976 98371 candidates47 3 90 = true := by decide +kernel
  have h98 : first 17505808047 34503422976 98371 candidates47 3 98 = true := by decide +kernel
  have h106 : first 17505808047 34503422976 98371 candidates47 3 106 = true := by decide +kernel
  have h114 : first 17505808047 34503422976 98371 candidates47 3 114 = true := by decide +kernel
  have h122 : first 17505808047 34503422976 98371 candidates47 3 122 = true := by decide +kernel
  have h130 : first 17505808047 34503422976 98371 candidates47 3 130 = true := by decide +kernel
  have h138 : first 17505808047 34503422976 98371 candidates47 3 138 = true := by decide +kernel
  have h146 : first 17505808047 34503422976 98371 candidates47 3 146 = true := by decide +kernel
  have h154 : first 17505808047 34503422976 98371 candidates47 3 154 = true := by decide +kernel
  have h162 : first 17505808047 34503422976 98371 candidates47 3 162 = true := by decide +kernel
  have h170 : first 17505808047 34503422976 98371 candidates47 3 170 = true := by decide +kernel
  have h178 : first 17505808047 34503422976 98371 candidates47 3 178 = true := by decide +kernel
  have h186 : first 17505808047 34503422976 98371 candidates47 3 186 = true := by decide +kernel
  have h194 : first 17505808047 34503422976 98371 candidates47 3 194 = true := by decide +kernel
  have h202 : first 17505808047 34503422976 98371 candidates47 3 202 = true := by decide +kernel
  have h210 : first 17505808047 34503422976 98371 candidates47 3 210 = true := by decide +kernel
  have h218 : first 17505808047 34503422976 98371 candidates47 3 218 = true := by decide +kernel
  have h226 : first 17505808047 34503422976 98371 candidates47 3 226 = true := by decide +kernel
  have h234 : first 17505808047 34503422976 98371 candidates47 3 234 = true := by decide +kernel
  have h242 : first 17505808047 34503422976 98371 candidates47 3 242 = true := by decide +kernel
  have h250 : first 17505808047 34503422976 98371 candidates47 3 250 = true := by decide +kernel
  have h258 : first 17505808047 34503422976 98371 candidates47 3 258 = true := by decide +kernel
  have h266 : first 17505808047 34503422976 98371 candidates47 3 266 = true := by decide +kernel
  have h274 : first 17505808047 34503422976 98371 candidates47 3 274 = true := by decide +kernel
  have h282 : first 17505808047 34503422976 98371 candidates47 3 282 = true := by decide +kernel
  exact (combine (combine (combine (combine (combine h34 h42)
    (combine h50 h58))
    (combine (combine h66 h74)
    (combine h82 h90)))
    (combine (combine (combine h98 h106)
    (combine h114 h122))
    (combine (combine h130 h138)
    (combine h146 h154))))
    (combine (combine (combine (combine h162 h170)
    (combine h178 h186))
    (combine (combine h194 h202)
    (combine h210 h218)))
    (combine (combine (combine h226 h234)
    (combine h242 h250))
    (combine (combine h258 h266)
    (combine h274 h282)))))

private lemma powers {a b c d i j k l F Q : ℕ} (pos : 0 < Q) (limit : 10^21 ≤ F*(a*b*c*d)*Q)
    (ha : Q ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (bound : F*a^i*b^j*c^k*d^l < 10^21) :
    i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 := by
  have base {p e : ℕ} (hp : Q ≤ p) (he : 0 < e) : p*Q^(e-1) ≤ p^e := by
    have h := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp (e-1))
    rwa [← pow_succ',Nat.sub_add_cancel he] at h
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left F (base ha hi)) (base (by omega : Q ≤ b) hj))
    (base (by omega : Q ≤ c) hk)) (base (by omega : Q ≤ d) hl)) bound
  have eq : F*(a*Q^(i-1))*(b*Q^(j-1))*(c*Q^(k-1))*(d*Q^(l-1)) =
      F*(a*b*c*d)*Q^((i-1)+(j-1)+(k-1)+(l-1)) := by
    simp only [pow_add]
    ring
  rw [eq] at h
  have sum : (i-1)+(j-1)+(k-1)+(l-1) < 1 := by
    by_contra! hlower
    have h' := lt_of_le_of_lt (Nat.mul_le_mul le_rfl
      (Nat.pow_le_pow_right (pos) hlower)) h
    exact limit.not_gt (by simpa using h')
  omega

set_option maxHeartbeats 1500000 in
private lemma tail47 {q r s t k l m o : ℕ} (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (qr : q < r) (rs : r < s) (st : s < t)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (sub : 34503422976*(q+1)*(r+1)*(s+1) < 2*17505808047*q*r*s)
    (size : 17505808047*q^k*r^l*s^m*t^o < 10^21)
    (x : ℕ) (hx : 0 < x) (up : x < 19) (mul : 18 ∣ x) (nx : x ≠ 12) (_ : x ≠ 14)
    (e : 34503422976*weight q k*weight r l*weight s m*weight t o =
       2*(17505808047*q^k*r^l*s^m*t^o)+x) : False := by
  have two := drop sub
  have one := drop two
  have hq : 68 ≤ q := by omega
  have hr : 137 ≤ r := by
    by_contra! low
    have est := Nat.mul_le_mul (show 137*q ≤ 136*(q+1) by omega) (show 137*r ≤ 136*(r+1) by omega)
    nlinarith only [est,two,Nat.zero_le (q*r)]
  have vol := volume (L := 203) qp rp sp qr rs st sub (by decide) (by decide)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := powers (by decide)
    (le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 17505808047 vol) (le_refl 68)))
    hq qr rs st hk hl hm ho size
  simp only [pow_one] at size
  simp only [weight,Nat.reduceAdd,pow_one,add_comm 1] at e
  have hs : s < 2501 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 17505808047 hq) hr) low) (low.trans st.le)) size
    norm_num at h
  have lq : q < 500 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 17505808047 low) (low.trans qr.le)) (low.trans (qr.trans rs).le))
      (low.trans (qr.trans (rs.trans st)).le)) size
    norm_num at h
  have xm : x = 18 := by omega
  exact exclude qp rp sp (by omega) (by omega) (by norm_num; omega) qr rs st hr hs (by decide)
    (by decide) (by decide) (by decide) size (Or.inr xm) e list47 rows47

private lemma last_three {q r s t L : ℕ} (rp : r.Prime) (sp : s.Prime) (rs : r < s) (st : s < t)
    (sub : 9595536192*(q+1)*(r+1)*(s+1) < 2*4868479161*q*r*s)
    (coef : L*(2*4868479161*q) ≤ (L+2)*(9595536192*(q+1))) : L^3 ≤ r*s*t := by
  let M := 2*4868479161*q
  let T := 9595536192*(q+1)
  change T*(r+1)*(s+1) < M*r*s at sub
  change L*M ≤ (L+2)*T at coef
  have pair : L*(r+s) < 2*(r*s) := by
    by_cases hl : L = 0
    · rw [hl,zero_mul]; exact Nat.mul_pos (by decide) (Nat.mul_pos rp.pos sp.pos)
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le T)
    nlinarith only [Nat.mul_le_mul_right (r*s) coef,Nat.mul_lt_mul_of_pos_left sub (Nat.pos_of_ne_zero hl),Nat.zero_le (L*T)]
  have bound : L^2 ≤ r*s := by
    apply le_of_mul_le_mul_right _ (Nat.mul_pos rp.pos sp.pos)
    nlinarith only [Nat.mul_le_mul_left (L^2) (amgm2 r s),Nat.pow_le_pow_left pair.le 2]
  have last : L ≤ t := by
    by_contra! h
    nlinarith only [bound,Nat.mul_le_mul (rs.trans st).le st.le,Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)]
  rw [pow_succ]
  exact Nat.mul_le_mul bound last

set_option maxHeartbeats 1600000 in
private lemma doubled {q r s t k l m o : ℕ} (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (qr : q < r) (rs : r < s) (st : s < t) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (sub : 9595536192*(q+1)*(r+1)*(s+1) < 2*4868479161*q*r*s)
    (size : 4868479161*q^k*r^l*s^m*t^o < 10^21)
    (x : ℕ) (hx : 0 < x) (up : x < 19) (mul : 18 ∣ x) (_ : x ≠ 12) (_ : x ≠ 14)
    (e : 9595536192*weight q k*weight r l*weight s m*weight t o =
       2*(4868479161*q^k*r^l*s^m*t^o)+x) : False := by
  have hd := drop (drop sub)
  have hq : 68 ≤ q := by omega
  have vol : 10^21 ≤ 4868479161*(q*r*s*t)*q := by
    by_cases h : 125 ≤ q
    · have v := volume (L := 203) qp rp sp qr rs st sub (by decide) (by decide)
      exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 4868479161 v) h)
    rw [mul_assoc q r s,mul_assoc q (r*s) t]
    by_cases z : 100 ≤ q
    · have v := last_three (L := 302) rp sp rs st sub (by omega)
      exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 4868479161 (Nat.mul_le_mul z v)) z)
    have v := last_three (L := 435) rp sp rs st sub (by omega)
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 4868479161 (Nat.mul_le_mul hq v)) hq)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := powers qp.pos vol le_rfl qr rs st hk hl hm ho size
  obtain rfl : x = 18 := by omega
  simp only [weight,Nat.reduceAdd,pow_one,add_comm 1] at e
  let T := 1066170688*(q+1)*(r+1)*(s+1)*(t+1)
  have e' : T = 2*(540942129*q*r*s*t)+2 := by
    unfold T
    apply Nat.mul_left_cancel (by decide : 0 < 9)
    convert e using 1 <;> ring
  have h : 3 ∣ 2*(540942129*q*r*s*t) := by
    apply dvd_mul_of_dvd_right
    iterate 4 apply dvd_mul_of_dvd_left
    decide
  have ne : ¬3 ∣ T := by omega
  have hh : T%3 = 2 := by omega
  simp only [T,Nat.prime_three.dvd_mul,not_or] at ne
  have res {p : ℕ} (pp : p.Prime) (hp : 3 < p) (hu : ¬3 ∣ p+1) : (p+1)%3 = 2 := by
    have n : ¬3 ∣ p := by rw [Nat.dvd_prime pp]; omega
    omega
  unfold T at hh
  rw [Nat.mul_mod,Nat.mul_mod _ (s+1),Nat.mul_mod _ (r+1),Nat.mul_mod 1066170688,
    res qp (by omega) ne.1.1.1.2,res rp (by omega) ne.1.1.2,res sp (by omega) ne.1.2,
    res tp (by omega) ne.2] at hh
  norm_num at hh

set_option maxHeartbeats 3000000 in
private lemma finish {f i j u q r s t k l m o : ℕ}
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hq : 49 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 81*7^f*13^i*23^j*47^u*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (81*7^f*13^i*23^j*47^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (81*7^f*13^i*23^j*47^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have q0 := qp.pos
  have r0 := rp.pos
  have s0 := sp.pos
  have t0 := tp.pos
  have pos : 0 < 81*7^f*13^i*23^j*47^u*q^k*r^l*s^m*t^o := by positivity
  have dv {g v w z : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :
      81*7^g*13^v*23^w*47^z*q*r*s*t ∣ 81*7^f*13^i*23^j*47^u*q^k*r^l*s^m*t^o := by
    have one {a b : ℕ} (h : 0 < b) : a ∣ a^b := by simpa using Nat.pow_dvd_pow a (show 1 ≤ b from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 81)
        (Nat.pow_dvd_pow 7 hg)) (Nat.pow_dvd_pow 13 hv)) (Nat.pow_dvd_pow 23 hw))
        (Nat.pow_dvd_pow 47 hz)) (one hk)) (one hl)) (one hm)) (one ho)
  have h1 : 1 ≤ u := hu
  have small {g v w z : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :=
    pref (by decide) (by decide) pos prim (dv hg hv hw hz) (by omega)
  have ql : 47 < q := by omega
  have rl : q < r := by omega
  have sl : r < s := by omega
  have tl : s < t := by omega
  have sub {g v w z : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :=
    prefix3 (by decide) qp rp sp (by decide) ql rl sl tl pos prim (dv hg hv hw hz)
  have fits {g v w z : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :=
    lt_of_le_of_lt (Nat.le_of_dvd pos (dv hg hv hw hz)) size
  have cap : f ≤ 2 := by
    by_contra! h
    exact excessVolume (S := 780595200) (F := 390434499) (L := 8552) qp rp sp rl sl tl
      (sub (by omega : 3 ≤ f) (by omega : 1 ≤ i) (by omega : 1 ≤ j) (by omega : 1 ≤ u))
      (fits (by omega : 3 ≤ f) (by omega : 1 ≤ i) (by omega : 1 ≤ j) (by omega : 1 ≤ u))
      (by decide) (by decide) (by decide)
  have shape : f = 1 ∨ f = 2 ∧ i = 1 := by
    by_contra! h
    have x := small (by omega : 2 ≤ f) (by omega : 2 ≤ i) hj h1
    exact (by decide : ¬ 1453997952 < 1450185282) x
  by_cases h : i = 1 ∨ i = 3 ∨ i = 5
  · refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho shape (K := 14)
      (by decide) ?_ ?_ ?_ size hw prim
    · rw [← mul_assoc,← mul_assoc,← mul_assoc]
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      rcases shape with rfl | ⟨rfl,_⟩ <;> decide
    · apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      rcases shape with rfl | ⟨rfl,rfl⟩
      · rcases h with rfl|rfl|rfl <;> decide
      decide
    · intro x hx xb dv n r
      omega
  have hf' : f = 1 := by omega
  subst f
  by_cases hi6 : 6 ≤ i
  · exact excessVolume (S := 5831094094848) (F := 2958481559943) (L := 203) qp rp sp rl sl tl
      (sub hf (by omega : 6 ≤ i) (by omega : 1 ≤ j) (by omega : 1 ≤ u))
      (fits hf (by omega : 6 ≤ i) (by omega : 1 ≤ j) (by omega : 1 ≤ u))
      (by decide) (by decide) (by decide)
  by_cases hi' : i = 4
  · by_cases z : 2 ≤ j
    · exact excessVolume (S := 795016371072) (F := 402633585081) (L := 232) qp rp sp rl sl tl
        (sub hf (by omega : 4 ≤ i) (by omega : 2 ≤ j) (by omega : 1 ≤ u))
        (fits hf (by omega : 4 ≤ i) (by omega : 2 ≤ j) (by omega : 1 ≤ u))
        (by decide) (by decide) (by decide)
    by_cases w : 2 ≤ u
    · exact excessVolume (S := 1622379701184) (F := 822772978209) (L := 210) qp rp sp rl sl tl
        (sub hf (by omega : 4 ≤ i) (by omega : 1 ≤ j) (by omega : 2 ≤ u))
        (fits hf (by omega : 4 ≤ i) (by omega : 1 ≤ j) (by omega : 2 ≤ u))
        (by decide) (by decide) (by decide)
    have hj' : j = 1 := by omega
    have hu' : u = 1 := by omega
    subst i j u
    refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho (K := 18)
      (Or.inl rfl) (by decide) (by decide) (by decide) ?_ size hw prim
    exact tail47 qp rp sp rl sl tl hk hl hm ho (sub hf (le_refl 4) hj h1) size
  have hi2 : i = 2 := by omega
  subst i
  by_cases h4 : 4 ≤ u
  · exact excessVolume (S := 21196743518016) (F := 10754470466649) (L := 203) qp rp sp rl sl tl
      (sub hf (le_refl 2) (by omega : 1 ≤ j) (by omega : 4 ≤ u))
      (fits hf (le_refl 2) (by omega : 1 ≤ j) (by omega : 4 ≤ u))
      (by decide) (by decide) (by decide)
  by_cases h3 : u = 3
  · by_cases h2 : 2 ≤ j
    · exact excessVolume (S := 10391663842560) (F := 5262825973041) (L := 232) qp rp sp rl sl tl
        (sub hf (le_refl 2) (by omega : 2 ≤ j) (by omega : 3 ≤ u))
        (fits hf (le_refl 2) (by omega : 2 ≤ j) (by omega : 3 ≤ u))
        (by decide) (by decide) (by decide)
    have hj' : j = 1 := by omega
    subst j u
    refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho (K := 702)
      (Or.inl rfl) (by decide) (by decide) (by decide) ?_ size hw prim
    intro x hx xb dv
    omega
  by_cases h2 : u = 2
  · by_cases h3 : 3 ≤ j
    · exact excessVolume (S := 5085634181760) (F := 2575425476169) (L := 233) qp rp sp rl sl tl
        (sub hf (le_refl 2) (by omega : 3 ≤ j) (by omega : 2 ≤ u))
        (fits hf (le_refl 2) (by omega : 3 ≤ j) (by omega : 2 ≤ u))
        (by decide) (by decide) (by decide)
    by_cases hj' : j = 2
    · subst j u
      refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho (K := 42)
        (Or.inl rfl) (by decide) (by decide) (by decide) ?_ size hw prim
      intro x hx xb dv
      omega
    have h : j = 1 := by omega
    subst j u
    refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho (K := 18)
      (Or.inl rfl) (by decide) (by decide) (by decide) ?_ size hw prim
    exact doubled qp rp sp tp rl sl tl hk hl hm ho (sub hf (le_refl 2) hj (le_refl 2)) size
  have hu' : u = 1 := by omega
  by_cases h4 : 4 ≤ j
  · exact excessVolume (S := 2487620437632) (F := 1260314594721) (L := 226) qp rp sp rl sl tl
      (sub hf (le_refl 2) (by omega : 4 ≤ j) (by omega : 1 ≤ u))
      (fits hf (le_refl 2) (by omega : 4 ≤ j) (by omega : 1 ≤ u))
      (by decide) (by decide) (by decide)
  by_cases h3 : j = 3
  · subst j u
    refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho (K := 54)
      (Or.inl rfl) (by decide) (by decide) (by decide) ?_ size hw prim
    intro x hx xb dv
    omega
  by_cases h2 : j = 2
  · subst j u
    refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho (K := 126)
      (Or.inl rfl) (by decide) (by decide) (by decide) ?_ size hw prim
    intro x hx xb dv
    omega
  have hj' : j = 1 := by omega
  subst j u
  refine general qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho (K := 54)
    (Or.inl rfl) (by decide) (by decide) (by decide) ?_ size hw prim
  intro x hx xb dv
  omega

end Fixed47

open Fixed47 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  rintro xs ys ⟨hxs,hys,hlen⟩ _
  obtain ⟨⟨q,k⟩,⟨r,l⟩,⟨s,m⟩,⟨t,o⟩,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.foldr,and_true] at hys
  obtain ⟨hq,_,qp,_,hk,qr,_,rp,_,hl,rs,_,sp,_,hm,st,_,tp,_,ho⟩ := hys
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,f⟩,_,⟨_,rfl,hf,_⟩,
    ⟨⟨y,i⟩,_,⟨_,rfl,hi,_⟩,⟨⟨z,j⟩,_,⟨_,rfl,hj,_⟩,
    ⟨⟨v,u⟩,_,⟨_,rfl,hu,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 4 = ew := hw trivial
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc]
  exact finish qp rp sp tp hq qr rs st hf hi hj hu hk hl hm ho
