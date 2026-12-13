import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- For B = 3²·7³·11·19·31, every extra power of 7 or 31 forces an abundant
proper divisor by the size bound. At the minimal prefix no tail prime can repeat.
The subset sums of the proper divisors of B cover [7,19935320], an interval
that lifts through all four tail primes. The excess is a positive multiple of 6
and cannot equal 6, by reduction modulo 9. -/
namespace Tail789
open Finset ArithmeticFunction

private def Covers (n u : ℕ) : Prop :=
  ∀ t, 7 ≤ t → t ≤ u → ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = t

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

private def initial : List ℕ := [1,3,7,9,11,19,21]

private def Window (b u : ℕ) : Prop := ∀ t, 7 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 20000673 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 21 64 := by
  have cert : ∀ t : Fin 65, 7 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 20000673 ∧ i ≤ 21 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 20000673 ∧ 19935320 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 20000673 ∧ d + 6 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Covers 20000673 19935320 := by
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

private lemma regular : Covers 20000673 19935320 := by
  exact extend (ds := [31,33,49,57,63,77,93,99,133,147,171,209,217,
    231,279,341,343,399,441,539,589,627,651,693,931,1023,1029,
    1197,1463,1519,1617,1767,1881,1953,2387,2793,3069,3087,3773,4123,4389,
    4557,4851,5301,6479,6517,7161,8379,10241,10633,11319,12369,13167,13671,16709,
    19437,19551,21483,28861,30723,31899,33957,37107,45353,50127,58311,58653,71687,86583,
    92169,95697,116963,136059,150381,202027,215061,259749,317471,350889,408177,606081,645183,952413,
    1052667,1818243,2222297,2857239,6666891])
    start (by decide +kernel)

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
    (wide : 7*p + 7 ≤ u) : Covers (n*p) (u*(p+1)) := by
  have step : ∀ k : ℕ, 7 ≤ k → k ≤ u → Covers (n*p) (u+k*p) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro h7 t lo hi
      by_cases ht : t ≤ u
      · simpa using attach (b := 0) hp fresh (h t lo ht) ⟨∅,by simp,by simp⟩
      · have ht' := attach hp fresh (h (t-7*p) (by omega) (by omega)) (h 7 le_rfl h7)
        rwa [Nat.sub_add_cancel (by omega : 7*p ≤ t)] at ht'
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

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

private lemma sigma_mul {n p s t F S : ℕ} (hn : sigma 1 n = s) (hp : sigma 1 p = t)
    (cop : Nat.Coprime n p) (factor : F = n*p) (value : S = s*t) : sigma 1 F = S := by
  rw [factor,isMultiplicative_sigma.map_mul_of_coprime cop.gcd_eq_one,hn,hp,value]

private lemma sigma31 : sigma 1 31 = 32 := by
  rw [sigma_one_apply 31,(by decide : Nat.Prime 31).divisors]
  decide

private lemma sigma31sq : sigma 1 (31^2) = 993 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
  decide

private lemma sum20000673 : sigma 1 20000673 = 39936000 := by
  have split : sigma 1 (3^2*7^3*11*19) = 1248000 := by
    rw [append_prime (p := 19) (by decide) (by decide),append_prime (p := 11) (by decide) (by decide),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (7^3)),
      sigma_one_apply_prime_pow Nat.prime_three,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
    decide
  exact sigma_mul split sigma31 (by decide) (by decide) (by decide)

private lemma sum140004711 : sigma 1 140004711 = 279651840 := by
  have split : sigma 1 (3^2*7^4*11*19) = 8739120 := by
    rw [append_prime (p := 19) (by decide) (by decide),append_prime (p := 11) (by decide) (by decide),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (7^4)),
      sigma_one_apply_prime_pow Nat.prime_three,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
    decide
  exact sigma_mul split sigma31 (by decide) (by decide) (by decide)

private lemma sum620020863 : sigma 1 620020863 = 1239264000 := by
  have split : sigma 1 (3^2*7^3*11*19) = 1248000 := by
    rw [append_prime (p := 19) (by decide) (by decide),append_prime (p := 11) (by decide) (by decide),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (7^3)),
      sigma_one_apply_prime_pow Nat.prime_three,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
    decide
  exact sigma_mul split sigma31sq (by decide) (by decide) (by decide)

/-- Divide a putative excess of 6 by 3. None of a+1,b+1,c+1,d+1 can
then vanish modulo 3. Their product must be 1, whereas the equation gives 2. -/
private lemma no_six {a b c d : ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 789 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (he : 39936000*(a+1)*(b+1)*(c+1)*(d+1) = 2*(20000673*a*b*c*d)+6) : False := by
  have eq : 13312000*(a+1)*(b+1)*(c+1)*(d+1) = 2*(6666891*a*b*c*d)+2 := by
    apply Nat.mul_left_cancel (by decide : 0 < 3)
    convert he using 1 <;> ring
  let M := 13312000*(a+1)*(b+1)*(c+1)*(d+1)
  have mt : 3 ∣ 2*(6666891*a*b*c*d) := by
    apply dvd_mul_of_dvd_right
    repeat apply dvd_mul_of_dvd_left
    decide
  have mod3 {p : ℕ} (pp : p.Prime) (ph : 789 ≤ p) (div : p+1 ∣ M) :
      p = 6*(p/6)+1 := by
    have odd := pp.eq_two_or_odd
    have nd : ¬3 ∣ p := by rw [Nat.dvd_prime pp]; omega
    have ne : ¬3 ∣ p+1 := by
      intro h
      have h' := h.trans div
      unfold M at h'
      omega
    have cases : p = 6*(p/6)+1 ∨ p = 6*(p/6)+3 ∨ p = 6*(p/6)+5 := by omega
    rcases cases with h|h|h <;> omega
  have ha' : a+1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _) _) _
  have hb' : b+1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _) _
  have hc' : c+1 ∣ M := dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  have hd' : d+1 ∣ M := Nat.dvd_mul_left _ _
  have ra := mod3 pa ha ha'
  have rb := mod3 pb (by omega) hb'
  have rc := mod3 pc (by omega) hc'
  have rd := mod3 pd (by omega) hd'
  have aux {x y p : ℕ} (h : x % 3 = y % 3) (res : p = 6*(p/6)+1) :
      x*(p+1) % 3 = y*2 % 3 := by
    rw [Nat.mul_mod x,Nat.mul_mod y,h,show (p+1)%3 = 2%3 by omega]
  have h := aux (aux (aux (aux (show 13312000 % 3 = 1 % 3 by decide) ra) rb) rc) rd
  rw [eq] at h
  omega

private lemma fresh {p : ℕ} (hp : p.Prime) (h : 789 ≤ p) : ¬ p ∣ 20000673 := by
  change ¬ p ∣ 9*343*11*19*31
  simp only [hp.dvd_mul]
  intro he
  rcases he with (((a|a)|a)|a)|a <;> exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) a

private lemma sigma_three {F a b c : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ab : a < b) (bc : b < c) (fa : ¬ a ∣ F) (fb : ¬ b ∣ F) (fc : ¬ c ∣ F) :
    sigma 1 (F*a*b*c) = sigma 1 F*(a+1)*(b+1)*(c+1) := by
  have h₁ : ¬ b ∣ F*a := by
    rw [pb.dvd_mul]
    exact not_or_intro fb (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have h₂ : ¬ c ∣ F*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro fc (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc)))
      (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  rw [append_prime pc h₂,append_prime pb h₁,append_prime pa fa]

/- A single extra factor of either 7 or 31 makes the first three tail primes
small enough to force an abundant proper divisor, even before adjoining d. -/
set_option maxHeartbeats 1200000 in
private lemma excess_power {n F a b c d : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ha : 789 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (which : F = 140004711 ∨ F = 620020863) (dv : F*a*b*c*d ∣ n)
    (pos : 0 < n) (bound : n < 10^21) (primitive : ∀ k ∈ n.properDivisors, k.Deficient) :
    False := by
  have Fmin : 140004711 ≤ F := by omega
  have fit := Nat.le_of_dvd pos dv
  have lim := lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.mul_le_mul_right c
    (Nat.mul_le_mul_right b (Nat.mul_le_mul_right a Fmin)))) (fit.trans_lt bound)
  have amax : a ≤ 1700 := by
    by_contra! high
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 140004711 high.le) (by omega : 1700 ≤ b))
      (by omega : 1700 ≤ c)) (by omega : 1700 ≤ d)) lim
    norm_num at h
  have bmax : b ≤ 2100 := by
    by_contra! high
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 140004711 ha) high.le) (by omega : 2100 ≤ c))
      (by omega : 2100 ≤ d)) lim
    norm_num at h
  have cmax : c ≤ 3500 := by
    by_contra! high
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 140004711 ha) (ha.trans ab.le)) high.le) (by omega : 3500 ≤ d)) lim
    norm_num at h
  have free {p : ℕ} (hp : p.Prime) (h : 789 ≤ p) : ¬ p ∣ F := by
    rcases which with rfl|rfl
    · change ¬ p ∣ 20000673*7
      rw [hp.dvd_mul]
      exact not_or_intro (fresh hp h) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    · change ¬ p ∣ 20000673*31
      rw [hp.dvd_mul]
      exact not_or_intro (fresh hp h) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have sg := sigma_three pa pb pc ab bc (free pa ha) (free pb (by omega)) (free pc (by omega))
  have fp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (show 0 < F by omega) pa.pos) pb.pos) pc.pos
  have sub : F*a*b*c < n := by
    apply lt_of_lt_of_le _ fit
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) fp
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ d).trans dv,sub⟩)
  unfold Nat.Deficient at de
  have low : sigma 1 F*(a+1)*(b+1)*(c+1) < 2*(F*a*b*c) := by
    rw [← sg,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have est := Nat.mul_le_mul (Nat.mul_le_mul (show 1701*a ≤ 1700*(a+1) by omega)
    (show 2101*b ≤ 2100*(b+1) by omega)) (show 3501*c ≤ 3500*(c+1) by omega)
  rcases which with rfl|rfl
  · rw [sum140004711] at low
    nlinarith only [est,low,Nat.zero_le (a*b*c)]
  · rw [sum620020863] at low
    nlinarith only [est,low,Nat.zero_le (a*b*c)]

private lemma exponents {a b c d i j k l : ℕ} (ha : 789 ≤ a) (ab : a < b)
    (bc : b < c) (cd : c < d) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (bound : 20000673*a^i*b^j*c^k*d^l < 10^21) : i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 := by
  have hb := ha.trans ab.le
  have hc := hb.trans bc.le
  have hd := hc.trans cd.le
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 20000673 (Nat.pow_le_pow_left ha i)) (Nat.pow_le_pow_left hb j))
    (Nat.pow_le_pow_left hc k)) (Nat.pow_le_pow_left hd l)) bound
  rw [mul_assoc 20000673,mul_assoc 20000673,mul_assoc 20000673,← pow_add,← pow_add,← pow_add] at h
  have upper : i+j+k+l < 5 := by
    by_contra! h₀
    have h' := lt_of_le_of_lt (Nat.mul_le_mul_left 20000673
      (Nat.pow_le_pow_right (by decide : 0 < 789) h₀)) h
    norm_num at h'
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma impossible {a b c d : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 789 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : 20000673*a*b*c*d < 10^21) (hw : Nat.Weird (20000673*a*b*c*d)) : False := by
  have fa := fresh pa ha
  have fb : ¬ b ∣ 20000673*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (fresh pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have fc : ¬ c ∣ 20000673*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro (fresh pc (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc))) (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  have fd : ¬ d ∣ 20000673*a*b*c := by
    rw [pd.dvd_mul,pd.dvd_mul,pd.dvd_mul]
    exact not_or_intro (not_or_intro (not_or_intro (fresh pd (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (by omega))) (Nat.not_dvd_of_pos_of_lt pb.pos (by omega)))
      (Nat.not_dvd_of_pos_of_lt pc.pos cd)
  have dh : d ≤ 102000 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 20000673 ha) (ha.trans ab.le)) (ha.trans (ab.trans bc).le))) bound
    omega
  have va := lift regular pa.pos fa (by omega)
  have vb := lift va pb.pos fb (by omega)
  have xa := Nat.le_mul_of_pos_right 19935320 (by omega : 0 < a+1)
  have xb := Nat.le_mul_of_pos_right (19935320*(a+1)) (by omega : 0 < b+1)
  have xc := Nat.le_mul_of_pos_right (19935320*(a+1)*(b+1)) (by omega : 0 < c+1)
  have vc := lift vb pc.pos fc (by omega)
  have vd := lift vc pd.pos fd (by omega)
  have total : (∑ i ∈ (20000673*a*b*c*d).properDivisors, i) + 20000673*a*b*c*d =
      39936000*(a+1)*(b+1)*(c+1)*(d+1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
      append_prime pd fd,append_prime pc fc,append_prime pb fb,append_prime pa fa,sum20000673]
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le h.le
  have eq : 39936000*(a+1)*(b+1)*(c+1)*(d+1) = 2*(20000673*a*b*c*d)+t := by omega
  have pos : 0 < 20000673*a*b*c*d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) pa.pos) pb.pos) pc.pos) pd.pos
  have cover : ∃ s ⊆ (20000673*a*b*c*d).properDivisors, ∑ i ∈ s, i = t := by
    by_cases big : 7 ≤ t
    · apply vd t big
      have aux (x : ℕ) (hx : 789 ≤ x) : 6*(x+1) ≤ 7*x := by omega
      have est := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (aux a ha)
        (aux b (ha.trans ab.le))) (aux c (ha.trans (ab.trans bc).le)))
        (aux d (ha.trans (ab.trans (bc.trans cd)).le))
      nlinarith only [est,eq,Nat.zero_le (a*b*c*d)]
    have gap : 6 ∣ t := by
      have h₁ : 6 ∣ 2*(20000673*a*b*c*d) := by
        apply Nat.mul_dvd_mul (dvd_refl 2) (show 3 ∣ 20000673*a*b*c*d from ?_)
        repeat apply dvd_mul_of_dvd_left
        decide
      apply (Nat.dvd_add_right h₁).mp
      rw [← eq]
      repeat apply dvd_mul_of_dvd_left
      decide
    have heq : t = 6 := by omega
    rw [heq] at eq
    exact (no_six pa pb pc pd ha ab bc cd eq).elim
  obtain ⟨s,hs,hsum⟩ := cover
  have hd := sum_sdiff hs (f := fun i => i)
  exact hw.2 ⟨pos,(20000673*a*b*c*d).properDivisors \ s,sdiff_subset,by omega⟩


end Tail789

open Tail789 in
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1.H2 := by
  intro xs ys h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩,⟨d,l⟩,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.foldr,and_true] at hys
  obtain ⟨ha,_,pa,_,hi,hb,_,pb,_,hj,hc,_,pc,_,hk,hd,_,pd,_,hl⟩ := hys
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,ex⟩,_,⟨_,rfl,hx,_⟩,
    ⟨⟨y,ey⟩,_,⟨_,rfl,_,hy⟩,⟨⟨z,ez⟩,_,⟨_,rfl,_,hz⟩,
    ⟨⟨v,ev⟩,_,⟨_,rfl,hv,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 2 = ew := hw trivial
  obtain rfl : 1 = ey := hy trivial
  obtain rfl : 1 = ez := hz trivial
  change 3 ≤ ex at hx
  change 1 ≤ ev at hv
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← mul_assoc]
  intro bound hw primitive
  have div {u v : ℕ} (hu : u ≤ ex) (hv : v ≤ ev) :
      3^2*7^u*11*19*31^v*a*b*c*d ∣ 3^2*7^ex*11*19*31^ev*a^i*b^j*c^k*d^l := by
    have one {p e : ℕ} (h : 0 < e) : p ∣ p^e := by
      simpa using Nat.pow_dvd_pow p (show 1 ≤ e from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (mul_dvd_mul_right (mul_dvd_mul_right (Nat.mul_dvd_mul (dvd_refl _)
        (Nat.pow_dvd_pow 7 hu)) 11) 19) (Nat.pow_dvd_pow 31 hv)) (one hi)) (one hj)) (one hk)) (one hl)
  have pos : 0 < 3^2*7^ex*11*19*31^ev*a^i*b^j*c^k*d^l := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (by decide)) (by decide))
      (pow_pos (by decide) _)) (pow_pos pa.pos _)) (pow_pos pb.pos _)) (pow_pos pc.pos _)) (pow_pos pd.pos _)
  obtain rfl | h := hx.eq_or_lt
  · obtain rfl | h := hv.eq_or_lt
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := exponents (b := b) (c := c) (d := d)
        ha (by omega) (by omega) (by omega) hi hj hk hl bound
      simp only [pow_one] at bound hw
      exact impossible pa pb pc pd ha (by omega) (by omega) (by omega) bound hw
    · exact excess_power pa pb pc ha (by omega) (by omega) (d := d) (by omega)
        (Or.inr rfl) (div le_rfl h) pos bound primitive
  · exact excess_power pa pb pc ha (by omega) (by omega) (d := d) (by omega)
      (Or.inl rfl) (div h hv) pos bound primitive

