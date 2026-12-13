import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- The proper divisors of B = 3·5·13·19·23·31·43 represent every integer
in [31,113490614]. Appending each of the three fresh primes stretches this
interval, covering all possible positive excesses σ(n)−2n except 30.
A divisibility certificate for the two smaller primes excludes that case. -/
namespace ThreePrimeTail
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
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 113591595 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 31 79 := by
  have cert : ∀ t : Fin 80, 31 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 113591595 ∧ i ≤ 31 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 113591595 ∧ 113490614 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 113591595 ∧ d + 30 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Covers 113591595 113490614 := by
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
private lemma regular : Covers 113591595 113490614 := by
  let weights := (([3,5,13,19,23,31,43] : List ℕ).sublists.map List.prod).insertionSort (· ≤ ·)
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


/-- For p = 6z+1 or 6z+5, test the two candidate factors Ap−T. -/
private def scan (A T C L : ℕ) : ℕ → ℕ → Bool
  | 0, z => (C % (A*(6*z+1)-T) != 0) && (C % (A*(6*z+5)-T) != 0)
  | k+1, z => decide (L ≤ 3*z) || (scan A T C L k z && scan A T C L k (z+2^k))

private def row (r : ℕ) : Bool :=
  let T := 227082240*(r+1)
  let A := 227183190*r-T
  let L := T/A+1
  Nat.gcd r (Nat.factorial 83) != 1 || scan A T (T*T+A*(T-30)) L 11 (max r L / 6)

private def rows : ℕ → ℕ → Bool
  | 0,r => row r
  | k+1,r => rows k r && rows k (r+2^k)

private lemma scan_sound {A T C L k z w : ℕ} (ok : scan A T C L k z = true)
    (lo : z ≤ w) (hi : w < z+2^k) (stop : 3*w < L) :
    ¬ (A*(6*w+1)-T) ∣ C ∧ ¬ (A*(6*w+5)-T) ∣ C := by
  induction k generalizing z with
  | zero =>
    have : w = z := by simp at hi; omega
    subst w
    simpa [scan,Nat.dvd_iff_mod_eq_zero] using ok
  | succ k ih =>
    simp only [scan,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h | ⟨hl,hr⟩
    · omega
    rw [pow_succ] at hi
    rcases lt_or_ge w (z+2^k) with h|h
    · exact ih hl lo h
    · exact ih hr h (by omega)

private lemma rows_sound {k r l : ℕ} (ok : rows k l = true) (lo : l ≤ r) (hi : r < l+2^k) :
    row r = true := by
  induction k generalizing l with
  | zero =>
    have : r = l := by simp at hi; omega
    subst r
    exact ok
  | succ k ih =>
    rw [rows,Bool.and_eq_true] at ok
    rw [pow_succ] at hi
    rcases lt_or_ge r (l+2^k) with h|h
    · exact ih ok.1 lo h
    · exact ih ok.2 h (by omega)

/- Separate blocks allow the kernel to discard the intermediate arithmetic between checks.
The first half has longer intervals for p, so we use smaller blocks there. -/
private lemma combine {k l : ℕ} (left : rows k l = true) (right : rows k (l+2^k) = true) :
    rows (k+1) l = true := by
  rw [rows,left,right]; rfl

set_option maxHeartbeats 8000000 in
private lemma block3361 : rows 7 3361 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block3489 : rows 7 3489 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block3617 : rows 7 3617 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block3745 : rows 7 3745 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block3873 : rows 7 3873 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block4001 : rows 7 4001 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block4129 : rows 7 4129 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block4257 : rows 7 4257 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block4385 : rows 7 4385 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block4513 : rows 7 4513 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block4641 : rows 7 4641 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block4769 : rows 7 4769 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block4897 : rows 7 4897 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block5025 : rows 7 5025 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block5153 : rows 7 5153 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block5281 : rows 7 5281 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block5409 : rows 8 5409 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block5665 : rows 8 5665 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block5921 : rows 8 5921 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block6177 : rows 8 6177 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block6433 : rows 8 6433 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block6689 : rows 8 6689 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block6945 : rows 8 6945 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma block7201 : rows 8 7201 = true := by decide +kernel

private lemma all_rows : rows 12 3361 = true := by
  exact combine
    (combine
      (combine
        (combine (combine block3361 block3489) (combine block3617 block3745))
        (combine (combine block3873 block4001) (combine block4129 block4257)))
      (combine
        (combine (combine block4385 block4513) (combine block4641 block4769))
        (combine (combine block4897 block5025) (combine block5153 block5281))))
    (combine
      (combine (combine block5409 block5665) (combine block5921 block6177))
      (combine (combine block6433 block6689) (combine block6945 block7201)))

/- The size and ordering bounds leave only rows 3361 ≤ r < 7457. If the excess is 30,
then (Ap−T)(Aq−T) = T²+A(T−30). The smaller prime p lies in [L,2L], L = ⌊T/A⌋+1. -/
set_option maxHeartbeats 1800000 in
private lemma exceptional {r p q : ℕ} (hr : r.Prime) (hp : p.Prime) (hlo : 3361 ≤ r)
    (hrp : r < p) (hpq : p < q)
    (exc : 227082240*(r+1)*(p+1)*(q+1) = 2*(113591595*r*p*q)+30)
    (cert : rows 12 3361 = true) : False := by
  let T := 227082240*(r+1)
  let A := 227183190*r-T
  let L := T/A+1
  have hT : 30 < T := by unfold T; omega
  have hA : A + T = 227183190*r := Nat.sub_add_cancel (by unfold T; omega)
  have pos : 0 < A := by unfold T at hA; omega
  have eq : A*p*q + 30 = T*(p+q+1) := by
    change T*(p+1)*(q+1) = _ at exc
    nlinarith only [exc,congrArg (fun x => x*p*q) hA]
  have lt : T < A*p := by
    by_contra! hn
    nlinarith only [eq,hT,Nat.mul_le_mul_right q hn,Nat.zero_le (T*p)]
  have lt' := lt.trans (Nat.mul_lt_mul_of_pos_left hpq pos)
  have lp : L ≤ p := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [mul_comm]; exact lt)
  have ph : p < 2*L + 1 := by
    by_contra! ge
    have hL : T < A*L := Nat.lt_mul_div_succ T pos
    nlinarith only [eq,lt',Nat.mul_le_mul_right q (Nat.mul_le_mul_left A ge),
      Nat.mul_le_mul_right q hL.le,Nat.mul_le_mul_left T hpq.le]
  have lhi : L ≤ 7200 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    unfold T at *
    omega
  have rhi : r < 7457 := by
    by_contra! ge
    have : L ≤ 3600 := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      unfold T at *
      omega
    omega
  have factor : A*p-T ∣ T*T + A*(T-30) := by
    refine ⟨A*q-T,?_⟩
    have h₁ := congrArg (fun x => x * (A*q-T)) (Nat.sub_add_cancel lt.le)
    have h₂ := congrArg (fun x => x * (A*p)) (Nat.sub_add_cancel lt'.le)
    have h₃ := congrArg (fun x => x * T) (Nat.sub_add_cancel lt'.le)
    have h₄ := congrArg (fun x => x * A) (Nat.sub_add_cancel hT.le)
    nlinarith only [h₁,h₂,h₃,h₄,congrArg (fun x => x*A) eq]
  have ok := rows_sound cert hlo (by norm_num; omega)
  have cop : Nat.gcd r (Nat.factorial 83) = 1 :=
    hr.coprime_iff_not_dvd.mpr (by rw [hr.dvd_factorial]; omega)
  simp only [row,cop,bne_self_eq_false,Bool.false_or] at ok
  change scan A T (T*T+A*(T-30)) L 11 (max r L / 6) = true at ok
  have odd := hp.eq_two_or_odd
  have nd : ¬3 ∣ p := by rw [Nat.dvd_prime hp]; omega
  have res : p = 6*(p/6)+1 ∨ p = 6*(p/6)+5 := by omega
  have test := scan_sound (w := p/6) ok (by omega) (by norm_num; omega) (by omega)
  rcases res with he|he
  · exact test.1 (by rw [← he]; exact factor)
  · exact test.2 (by rw [← he]; exact factor)

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

set_option maxRecDepth 8192 in
private lemma base_sum : sigma 1 113591595 = 227082240 := by
  change sigma 1 (3*5*13*19*23*31*43) = _
  rw [append_prime (p := 43) (by decide),
      append_prime (p := 31) (by decide),
      append_prime (p := 23) (by decide),
      append_prime (p := 19) (by decide),
      append_prime (p := 13) (by decide),
      append_prime (p := 5) (by decide),
      sigma_one_apply 3, Nat.prime_three.divisors] <;> decide

private lemma fresh {p : ℕ} (hp : p.Prime) (h : 3361 ≤ p) : ¬ p ∣ 113591595 := by
  change ¬ p ∣ 3*5*13*19*23*31*43
  simp only [hp.dvd_mul]
  intro he
  rcases he with (((((a|a)|a)|a)|a)|a)|a <;> exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) a


set_option maxHeartbeats 1200000 in
private lemma impossible {r p q : ℕ} (hr : r.Prime) (hp : p.Prime) (hq : q.Prime)
    (hlo : 3361 ≤ r) (hrp : r < p) (hpq : p < q) (bound : 113591595*r*p*q < 10^21)
    (hw : Nat.Weird (113591595*r*p*q)) (cert : rows 12 3361 = true) : False := by
  have hrf := fresh hr hlo
  have hpf : ¬ p ∣ 113591595*r := by
    rw [hp.dvd_mul]
    exact not_or_intro (fresh hp (by omega)) (Nat.not_dvd_of_pos_of_lt hr.pos hrp)
  have hqf : ¬ q ∣ 113591595*r*p := by
    rw [hq.dvd_mul,hq.dvd_mul]
    exact not_or_intro (not_or_intro (fresh hq (by omega))
      (Nat.not_dvd_of_pos_of_lt hr.pos (hrp.trans hpq))) (Nat.not_dvd_of_pos_of_lt hp.pos hpq)
  have qhi : q ≤ 1000000 := by
    have ht := lt_of_le_of_lt (Nat.mul_le_mul_right q (Nat.mul_le_mul
      (Nat.mul_le_mul_left 113591595 hlo) (hlo.trans hrp.le))) bound
    omega
  have v := lift regular hr.pos hrf (by omega)
  have v' := lift v hp.pos hpf (by omega)
  have v'' := lift v' hq.pos hqf (by
    nlinarith only [qhi,Nat.zero_le r,Nat.zero_le p,Nat.zero_le (r*p)])
  have total : (∑ i ∈ (113591595*r*p*q).properDivisors, i) + 113591595*r*p*q =
      227082240*(r+1)*(p+1)*(q+1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
        append_prime hq hqf,append_prime hp hpf,append_prime hr hrf,base_sum]
  have ha := hw.1
  unfold Nat.Abundant at ha
  obtain ⟨t, he⟩ := Nat.exists_eq_add_of_le ha.le
  have eq : 227082240*(r+1)*(p+1)*(q+1) = 2*(113591595*r*p*q) + t := by omega
  have lo : 31 ≤ t := by
    have : t ≠ 30 := fun h => exceptional hr hp hlo hrp hpq (by omega) cert
    have hd : 30 ∣ t := by
      apply (Nat.dvd_add_right (show 30 ∣ 2 * (113591595*r*p*q) by
        rw [← mul_assoc,← mul_assoc,← mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _)).mp
      rw [← eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
    omega
  have hi : t ≤ 113490614*(r+1)*(p+1)*(q+1) := by
    have aux (x : ℕ) (hx : 3361 ≤ x) : 4*(x+1) ≤ 5*x := by omega
    have est := Nat.mul_le_mul (Nat.mul_le_mul (aux r hlo) (aux p (by omega))) (aux q (by omega))
    nlinarith only [est,eq,Nat.zero_le (r*p*q)]
  obtain ⟨s,hs,hsum⟩ := v'' t lo hi
  have hd := sum_sdiff hs (f := fun i => i)
  exact hw.2 ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hr.pos) hp.pos) hq.pos,
    (113591595*r*p*q).properDivisors \ s, sdiff_subset, by omega⟩

private lemma exponents {r p q e f g : ℕ} (hr : 3361 ≤ r) (hp : r < p) (hq : p < q)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (bound : 113591595 * r^e * p^f * q^g < 10^21) : e = 1 ∧ f = 1 ∧ g = 1 := by
  have aux {x k : ℕ} (hx : 3361 ≤ x) (hk : 0 < k) : 3361 ≤ x^k :=
    hx.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < x) hk)
  have top : 113591595 * (3361^2) * 3361 * 3361 < 10^21 → False := by decide
  have hl := aux (x:=r) hr he
  have hm := aux (x:=p) (by omega) hf
  have hqg := aux (x:=q) (by omega) hg
  have lower {x k : ℕ} (hx : 3361 ≤ x) (hk : 2 ≤ k) : 3361^2 ≤ x^k :=
    (Nat.pow_le_pow_left hx 2).trans (Nat.pow_le_pow_right (by omega) hk)
  by_cases h : 2 ≤ e
  · exact False.elim (top (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (lower hr h)) hm) hqg) bound))
  by_cases h' : 2 ≤ f
  · have ht := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 113591595 hl) (lower (by omega : 3361 ≤ p) h')) hqg) bound
    norm_num at ht
  by_cases h'' : 2 ≤ g
  · have ht := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 113591595 hl) hm) (lower (by omega : 3361 ≤ q) h'')) bound
    norm_num at ht
  omega

end ThreePrimeTail

open ThreePrimeTail in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro xs ys h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨r,e⟩,⟨p,f⟩,⟨q,g⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr, and_true] at hys
  obtain ⟨hr,_,pr,_,he,hp,_,pp,_,hf,hq,_,pq,_,hg⟩ := hys
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨_,rfl,_,ha⟩,⟨⟨b,eb⟩,_,⟨_,rfl,_,hb⟩,⟨⟨c,ec⟩,_,⟨_,rfl,_,hc⟩,
    ⟨⟨d,ed⟩,_,⟨_,rfl,_,hd⟩,⟨⟨i,ei⟩,_,⟨_,rfl,_,hi⟩,⟨⟨j,ej⟩,_,⟨_,rfl,_,hj⟩,
    ⟨⟨k,ek⟩,_,⟨_,rfl,_,hk⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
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
  obtain ⟨rfl,rfl,rfl⟩ := exponents (p := p) (q := q) hr (by omega) (by omega) he hf hg bound
  simp only [pow_one] at bound hw
  exact impossible pr pp pq hr (by omega) (by omega) bound hw all_rows

