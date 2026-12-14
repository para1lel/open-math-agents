import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- For 3⁴·5 and eight larger ordered prime powers, the first such prime is
at most 73 if 5 occurs once. A binary subset-sum certificate starts an
interval containing the multiples of 3 and all numbers above 119 in range.
When 5 repeats, begin at 2025 with just four missing sums. The intervals
extend over all powers, and deleting the largest prime bounds the excess.

Parity and the 11 factor in σ(3⁴) leave only the gap 2 to exclude. If 5
occurs at least four times, apply AM-GM to the eight reciprocal primes.
If any larger prime repeats and 5 repeats, split the reciprocal of the
smallest prime in two before applying AM-GM. In each case n < 10²¹ forces
a larger excess. The remaining exponent patterns are impossible mod 3. -/

namespace OMA.OddWeird405
open Finset

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

-- Compare the two proper divisors obtained by reducing the last exponent.
private theorem upper {u q j z : ℕ} (hu : 0 < u) (hq : q.Prime) (hc : u.Coprime q)
    (hd : ∀ x ∈ (u*q^(j+1)).properDivisors, x.Deficient)
    (hz : ∑ i ∈ (u*q^(j+1)).divisors, i = 2*(u*q^(j+1)) + z) : z ≤ 2*u*q^j := by
  have lt := lt_mul_of_one_lt_right hu (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have s1 := sigma_lt hd (dvd_mul_right ..) lt
  have sublt : u*q^j < u*q^(j+1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hu (pow_pos hq.pos _)) hq.one_lt
  have s2 := sigma_lt hd (mul_dvd_mul_left u (pow_dvd_pow q (Nat.le_succ j))) sublt
  rw [(hc.pow_right j).sum_divisors_mul, geom_eq hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, geom_eq hq, geom, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega

private theorem geom_le {p c : ℕ} (cp : c ≤ p) (cp0 : 1 ≤ c) (i : ℕ) :
    geom p i * (c-1) ≤ p^i*c := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, add_mul]
    have h : geom p i * (c-1) ≤ p^(i+1) := ih.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ cp)
    calc
      _ ≤ p^(i+1)*1 + p^(i+1)*(c-1) := Nat.add_le_add_right (by simpa using h) _
      _ = p^(i+1)*c := by rw [← mul_add, show 1+(c-1)=c by omega]

private theorem mul_bound {x n d m y a b c : ℕ} (h : x*d ≤ n*m) (r : y*b ≤ a*c) :
    x*y*(d*b) ≤ n*a*(m*c) := by
  rw [mul_mul_mul_comm x, mul_mul_mul_comm n]
  exact Nat.mul_le_mul h r


private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private def core (d : ℕ) := 3^4*5^(d+1)

private theorem core_coprime (d : ℕ) {u : ℕ} (hu : u.Prime) (ul : 15 ≤ u) : (core d).Coprime u := by
  exact coprime_step (by decide : Nat.Prime 5) hu (by omega)
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h => (by omega : 3<u).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hu).mp h)) |>.pow_left 4) (d+1)

private theorem core_sum (d : ℕ) : (∑ x ∈ (core d).divisors, x) = 121*geom 5 (d+1) := by
  unfold core
  rw [((by decide : Nat.Coprime (3^4) 5).pow_right (d+1)).sum_divisors_mul, geom_eq (by decide : Nat.Prime 5),
      show (∑ x ∈ ((3^4:ℕ)).divisors, x) = 121 by decide +kernel]

private theorem core_ratio {j k : ℕ} (h : j ≤ k) :
    (121*geom 5 (j+1))*(core k) ≤ core j*(121*geom 5 (k+1)) := by
  induction k, h using Nat.le_induction with
  | base => exact le_of_eq (mul_comm ..)
  | succ k _ ih =>
    have more : geom 5 (k+1) * 5 ≤ geom 5 (k+1+1) := by
      have h := geom_le (by decide : 5 ≤ 5) (by decide) (k+1)
      rw [show geom 5 (k+1+1) = geom 5 (k+1) + 5^(k+1+1) by rfl]
      omega
    have bound := Nat.mul_le_mul_left (core j) (Nat.mul_le_mul_left 121 more)
    have ih5 := Nat.mul_le_mul_right 5 ih
    rw [mul_assoc (_ * _), mul_assoc (core j), mul_assoc 121 (geom 5 (k+1)) 5] at ih5
    rw [show core (k+1) = core k * 5 by unfold core; ring]
    exact ih5.trans bound

private def allowed (first : Bool) (z : ℕ) : Prop :=
  if first then z % 3 = 0 ∨ 119 < z else z ≠ 2 ∧ z ≠ 7 ∧ z ≠ 11 ∧ z ≠ 22

private instance (first : Bool) (z : ℕ) : Decidable (allowed first z) := by
  unfold allowed
  infer_instance

private theorem large (b : Bool) {z : ℕ} (h : 119 < z) : allowed b z := by
  unfold allowed; split <;> omega

private def Covers (b : Bool) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → allowed b z → ∃ T ⊆ A, ∑ x ∈ T, x = z

private theorem Covers.adjoin {b₀ : Bool} {A : Finset ℕ} {n d : ℕ} (h : Covers b₀ A n) (hd : d ∉ A)
    (gap : d+119 ≤ n) : Covers b₀ (insert d A) (n + d) := by
  intro z hi hall
  by_cases hz : z ≤ n
  · obtain ⟨T,ht,e⟩ := h z hz hall
    exact ⟨T,ht.trans (subset_insert ..),e⟩
  obtain ⟨T,ht,e⟩ := h (z-d) (by omega) (large _ (by omega))
  refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
  rw [sum_insert (fun hx => hd (ht hx)), e]
  omega

private theorem lift {b₀ : Bool} {A p n : ℕ} (ha : Covers b₀ A.properDivisors n)
    (hp : p.Prime) (hc : A.Coprime p) (gap : 3*p+119 ≤ n) (i : ℕ) :
    Covers b₀ (A*p^i).properDivisors (n*p^i) := by
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro z hi hall
    have sub : A.properDivisors ⊆ (A*p^i*p).properDivisors := by
      intro d hd
      obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨(a.trans (dvd_mul_right ..)).trans (dvd_mul_right ..),
        b.trans_le ((Nat.le_mul_of_pos_right _ (pow_pos hp.pos i)).trans (Nat.le_mul_of_pos_right _ hp.pos))⟩
    by_cases hz : z ≤ n
    · obtain ⟨T,hT,eT⟩ := ha z hz hall
      exact ⟨T,hT.trans sub,eT⟩
    let b := (z-120)/p
    let y := 3*(b/3)
    have yt : y ≤ b ∧ b ≤ y+2 ∧ allowed b₀ y := by
      have br : b%3 + y = b := Nat.mod_add_div b 3
      have by3 : y%3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right ..)
      unfold allowed; split <;> omega
    have bh : b*p ≤ z-120 := Nat.div_mul_le_self _ _
    have bl : z-120 < b*p+p := Nat.lt_div_mul_add (a := z-120) hp.pos
    have yh := (Nat.mul_le_mul_right p yt.1).trans bh
    have yl := Nat.mul_le_mul_right p yt.2.1
    rw [add_mul, two_mul] at yl
    obtain ⟨T,hT,eT⟩ := ha (z-y*p) (by omega) (large _ (by omega))
    obtain ⟨U,hU,eU⟩ := ih y (Nat.le_of_mul_le_mul_right (by omega) hp.pos) yt.2.2
    have dis : Disjoint T (U.image (· * p)) := by
      refine disjoint_left.mpr ?_
      intro d hd h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact hp.coprime_iff_not_dvd.mp hc.symm
        ((dvd_mul_left ..).trans (Nat.mem_properDivisors.mp (hT hd)).1)
    refine ⟨T ∪ U.image (· * p),union_subset (hT.trans sub) ?_,?_⟩
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt hp.pos⟩
    · rw [sum_union dis, sum_image, eT]
      · rw [← sum_mul, eU]; omega
      · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp.pos e

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def seed : List ℕ := [1,3,5,9,11,15,33,45,55,99,165]

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 119 ≤ n) && growth (n+d) L

private theorem extend {b₀ : Bool} {L : List ℕ} {A : Finset ℕ} {n m : ℕ} (base : Covers b₀ A (n*m)) (mp : 0 < m)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d*m ∉ A) (ok : growth n L = true) :
    Covers b₀ (A ∪ (L.toFinset.image (· * m))) ((n+L.sum)*m) := by
  induction L generalizing A n with
  | nil => simpa using base
  | cons d L ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have t := Nat.mul_le_mul_right m ok.1
    rw [add_mul] at t
    have step : Covers b₀ (insert (d*m) A) ((n+d)*m) := by
      rw [add_mul]
      exact base.adjoin (dis d (by simp)) (by omega)
    have rest : ∀ x ∈ L, x*m ∉ insert (d*m) A := by
      intro x hx h
      rcases mem_insert.mp h with h | h
      · exact hn ((Nat.eq_of_mul_eq_mul_right mp h) ▸ hx)
      · exact dis x (by simp [hx]) h
    simpa only [List.toFinset_cons, image_insert, union_insert, insert_union,
      List.sum_cons, add_assoc] using ih step nd rest ok.2

private def smallSeed (u : ℕ) := [1,3,5,9,15,27,45,81,135,u,3*u]

private theorem small_cert : ∀ u ∈ Finset.Ico 17 74, u.Prime →
    (smallSeed u).Nodup ∧ ∀ z ∈ range (202+4*u), allowed true z → possible (smallSeed u) z = true := by
  decide +kernel

private theorem small_first {u : ℕ} (hu : u.Prime) (ul : 17 ≤ u) (uu : u ≤ 73) :
    Covers true (405*u).properDivisors (180*u) := by
  obtain ⟨hn,cert⟩ := small_cert u (mem_Ico.mpr ⟨ul,by omega⟩) hu
  have base : Covers true (smallSeed u).toFinset (201+4*u) := by
    intro z hz ok
    exact possible_sound hn (cert z (mem_range.mpr (by omega)) ok)
  let L : List ℕ := [5*u,9*u,15*u,27*u,45*u,81*u]
  have checks : L.Nodup ∧ (∀ d ∈ L, d*1 ∉ (smallSeed u).toFinset) ∧
      growth (201+4*u) L ∧ 180*u ≤ 201+4*u+L.sum ∧
      (∀ d ∈ smallSeed u ++ L, d ∣ 405*u ∧ d < 405*u) := by
    have all : ∀ t ∈ Ico 17 74, t.Prime →
        let F := [5*t,9*t,15*t,27*t,45*t,81*t]
        F.Nodup ∧ (∀ d ∈ F, d*1 ∉ (smallSeed t).toFinset) ∧
        growth (201+4*t) F ∧ 180*t ≤ 201+4*t+F.sum ∧
        (∀ d ∈ smallSeed t ++ F, d ∣ 405*t ∧ d < 405*t) := by decide +kernel
    exact all u (mem_Ico.mpr ⟨ul,by omega⟩) hu
  obtain ⟨nd, dis, gd, bd, mem⟩ := checks
  have c := extend (m:=1) (by simpa : Covers true (smallSeed u).toFinset ((201+4*u)*1))
    (by decide) nd dis gd
  simp only [mul_one,image_id'] at c
  intro z hz ok
  obtain ⟨T,hT,eT⟩ := c z (hz.trans bd) ok
  refine ⟨T,hT.trans ?_,eT⟩
  intro d hd
  apply Nat.mem_properDivisors.mpr
  apply mem
  simpa only [mem_union,List.mem_toFinset,List.mem_append] using hd

private def largeSeed : List ℕ := [1,3,5,9,15,25,27,45,75,81,135,225,405,675]

private theorem large_first : Covers false (2025:ℕ).properDivisors 1300 := by
  have cert : ∀ z ∈ range 1301, allowed false z → possible largeSeed z = true := by decide +kernel
  intro z hz ok
  obtain ⟨T,hT,eT⟩ := possible_sound (by decide : largeSeed.Nodup) (cert z (mem_range.mpr (by omega)) ok)
  refine ⟨T,hT.trans ?_,eT⟩
  have test : ∀ d ∈ largeSeed, d ∣ 2025 ∧ d < 2025 := by decide +kernel
  exact fun d hd => Nat.mem_properDivisors.mpr (test d (List.mem_toFinset.mp hd))

private theorem large_base (i : ℕ) :
    Covers false (2025*5^i:ℕ).properDivisors (1300*5^i) := by
  induction i with
  | zero => simpa using large_first
  | succ i ih =>
    let L : List ℕ := [125,375,1125,2025,3375]
    have cert : L.Nodup ∧ (∀ x ∈ L, (¬x ∣ 2025 ∨ 2025 ≤ x) ∧ x ∣ 2025*5 ∧ x < 2025*5) ∧
        growth 1300 L ∧ 1300*5 ≤ 1300+L.sum := by decide +kernel
    have mp := pow_pos (by decide : 0 < 5) i
    have dis : ∀ d ∈ L, d*5^i ∉ (2025*5^i:ℕ).properDivisors := by
      intro d hd h
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp h
      rcases (cert.2.1 d hd).1 with h | h
      · exact h ((Nat.mul_dvd_mul_iff_right mp).mp dv)
      · exact lt.not_ge (Nat.mul_le_mul_right _ h)
    have step := extend ih mp cert.1 dis cert.2.2.1
    intro z hi ok
    rw [pow_succ', ← mul_assoc] at hi ⊢
    obtain ⟨T,hT,eT⟩ := step z (hi.trans (Nat.mul_le_mul_right _ cert.2.2.2)) ok
    refine ⟨T,hT.trans (union_subset ?_ ?_),eT⟩
    · intro d hd
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
      rw [mul_right_comm (2025:ℕ)]
      exact Nat.mem_properDivisors.mpr ⟨dv.trans (dvd_mul_right ..),lt.trans_le (Nat.le_mul_of_pos_right _ (by decide))⟩
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨dv,lt⟩ := (cert.2.1 _ (List.mem_toFinset.mp hx)).2
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv _,Nat.mul_lt_mul_of_pos_right lt mp⟩

private def digits405 : List ℕ := [1,3,5,9,15,27,45,81,135]

private theorem shift405 : ∀ u ∈ Ico 17 74, u.Prime → ∀ r ∈ range u,
    ∃ j ∈ range 3, possible digits405 (r+j*u) = true := by decide +kernel

private theorem repeat_first {u : ℕ} (hu : u.Prime) (ul : 17 ≤ u) (uu : u ≤ 73) (a : ℕ) :
    Covers true (405*u^(a+1)).properDivisors (180*u^(a+1)) := by
  induction a with
  | zero => simpa only [zero_add,pow_one] using small_first hu ul uu
  | succ a ih =>
    rw [pow_succ u (a+1),← mul_assoc,← mul_assoc]
    intro z hi ok
    by_cases sm : z ≤ 180*u
    · obtain ⟨T,hT,eT⟩ := small_first hu ul uu z sm ok
      refine ⟨T, hT.trans ?_, eT⟩
      intro d hd
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
      rw [mul_right_comm (405:ℕ)]
      exact Nat.mem_properDivisors.mpr ⟨dv.trans (dvd_mul_right ..),lt.trans_le
        (Nat.le_mul_of_pos_right _ (pow_pos hu.pos _))⟩
    let r := z%u
    obtain ⟨j,hj,cert⟩ := shift405 u (mem_Ico.mpr ⟨ul,by omega⟩) hu r
      (mem_range.mpr (Nat.mod_lt z hu.pos))
    have jb := mem_range.mp hj
    obtain ⟨T,hT,eT⟩ := possible_sound (by decide : digits405.Nodup) cert
    have tsub : T ⊆ (405:ℕ).properDivisors := hT.trans (by decide +kernel)
    have yl : 180 ≤ z/u := (Nat.le_div_iff_mul_le hu.pos).mpr (by omega)
    have yu : z/u ≤ 180*u^(a+1) := Nat.le_of_mul_le_mul_right
      ((Nat.div_mul_le_self z u).trans hi) hu.pos
    let y := z/u-j
    obtain ⟨U,hU,eU⟩ := ih y (by unfold y; omega) (large _ (by unfold y; omega))
    have hc : (405:ℕ).Coprime u := core_coprime 0 hu (by omega)
    have dis : Disjoint T (U.image (· * u)) := by
      refine disjoint_left.mpr ?_
      intro d hd h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact hu.coprime_iff_not_dvd.mp hc.symm
        ((dvd_mul_left ..).trans (Nat.mem_properDivisors.mp (tsub hd)).1)
    refine ⟨T ∪ U.image (· * u),union_subset ?_ ?_,?_⟩
    · intro d hd
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (tsub hd)
      exact Nat.mem_properDivisors.mpr ⟨(dv.trans (dvd_mul_right ..)).trans (dvd_mul_right ..),
        lt.trans_le ((Nat.le_mul_of_pos_right _ (pow_pos hu.pos _)).trans (Nat.le_mul_of_pos_right _ hu.pos))⟩
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv u,Nat.mul_lt_mul_of_pos_right lt hu.pos⟩
    · rw [sum_union dis, sum_image, eT]
      · rw [← sum_mul,eU,add_assoc,← add_mul,show j+y=z/u by unfold y; omega,mul_comm _ u]
        exact Nat.mod_add_div z u
      · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hu.pos e

private theorem lift_first {u d : ℕ} (hu : u.Prime) (ul : 17 ≤ u) (uu : u ≤ 200)
    (low : d = 0 → u ≤ 73) (a : ℕ) :
    Covers (decide (d=0)) (core d*u^(a+1)).properDivisors (180*5^d*u^(a+1)) := by
  cases d with
  | zero => exact repeat_first hu ul (low rfl) a
  | succ i =>
    have eq : core (i+1) = 2025*5^i := by unfold core; ring
    have init : Covers false (core (i+1)).properDivisors (180*5^(i+1)) := by
      rw [eq]
      intro z hz ok
      apply large_base i z _ ok
      rw [pow_succ] at hz; omega
    have lb := Nat.pow_le_pow_right (by decide : 0 < 5) (show 1 ≤ i+1 by omega)
    exact lift init hu (core_coprime _ hu (by omega)) (by omega) (a+1)

set_option maxHeartbeats 1100000 in
private theorem limits {u t s r p q w v : ℕ} (ul : 17 ≤ u)
    (ut : u+2 ≤ t) (ts : t+2 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q)
    (qw : q+2 ≤ w) (wv : w+2 ≤ v) (hs : 405*u*t*s*r*p*q*w*v < 10^21) :
    u ≤ 200 ∧ t ≤ 300 ∧ s ≤ 500 ∧ r ≤ 900 ∧ p ≤ 2100 ∧ q ≤ 9000 ∧ w ≤ 160000 ∧ v ≤ 810000000 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 405*200*200*200*200*200*200*200*200)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 405) (by omega : 200 ≤ u)) (by omega : 200 ≤ t)) (by omega : 200 ≤ s)) (by omega : 200 ≤ r)) (by omega : 200 ≤ p)) (by omega : 200 ≤ q)) (by omega : 200 ≤ w)) (by omega : 200 ≤ v)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 405*17*300*300*300*300*300*300*300)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 405) (by omega : 17 ≤ u)) (by omega : 300 ≤ t)) (by omega : 300 ≤ s)) (by omega : 300 ≤ r)) (by omega : 300 ≤ p)) (by omega : 300 ≤ q)) (by omega : 300 ≤ w)) (by omega : 300 ≤ v)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 405*17*19*500*500*500*500*500*500)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 405) (by omega : 17 ≤ u)) (by omega : 19 ≤ t)) (by omega : 500 ≤ s)) (by omega : 500 ≤ r)) (by omega : 500 ≤ p)) (by omega : 500 ≤ q)) (by omega : 500 ≤ w)) (by omega : 500 ≤ v)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 405*17*19*21*900*900*900*900*900)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 405) (by omega : 17 ≤ u)) (by omega : 19 ≤ t)) (by omega : 21 ≤ s)) (by omega : 900 ≤ r)) (by omega : 900 ≤ p)) (by omega : 900 ≤ q)) (by omega : 900 ≤ w)) (by omega : 900 ≤ v)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 405*17*19*21*23*2100*2100*2100*2100)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 405) (by omega : 17 ≤ u)) (by omega : 19 ≤ t)) (by omega : 21 ≤ s)) (by omega : 23 ≤ r)) (by omega : 2100 ≤ p)) (by omega : 2100 ≤ q)) (by omega : 2100 ≤ w)) (by omega : 2100 ≤ v)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 405*17*19*21*23*25*9000*9000*9000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 405) (by omega : 17 ≤ u)) (by omega : 19 ≤ t)) (by omega : 21 ≤ s)) (by omega : 23 ≤ r)) (by omega : 25 ≤ p)) (by omega : 9000 ≤ q)) (by omega : 9000 ≤ w)) (by omega : 9000 ≤ v)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 405*17*19*21*23*25*27*160000*160000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 405) (by omega : 17 ≤ u)) (by omega : 19 ≤ t)) (by omega : 21 ≤ s)) (by omega : 23 ≤ r)) (by omega : 25 ≤ p)) (by omega : 27 ≤ q)) (by omega : 160000 ≤ w)) (by omega : 160000 ≤ v)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 405*17*19*21*23*25*27*29*810000000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 405) (by omega : 17 ≤ u)) (by omega : 19 ≤ t)) (by omega : 21 ≤ s)) (by omega : 23 ≤ r)) (by omega : 25 ≤ p)) (by omega : 27 ≤ q)) (by omega : 29 ≤ w)) (by omega : 810000000 ≤ v)))

private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

set_option maxHeartbeats 1000000 in
private theorem scale {d a b c h i j l m u t s r p q w v : ℕ}
    (hu : u.Prime) (_ul : 15 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t)
    (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hv : v.Prime) (wv : w+2 ≤ v)
    (ul₁ : 17 ≤ u)
    (hs : 405*u*t*s*r*p*q*w*v < 10^21)
    (ab : 2*(core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1)) <
      (121*geom 5 (d+1))*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)*geom v (m+1)) :
    Covers (decide (d=0)) (core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1)).properDivisors
      (180*5^d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1)) := by
  obtain ⟨uu,tu,su,ru,pu,qu,wu,vu⟩ := limits ul₁ ut ts sr rp pq qw wv hs
  have low : d = 0 → u ≤ 73 := by
    intro hd
    by_contra! huge
    have a₀ : (121*geom 5 (d+1))*405 ≤ core d * 726 := by subst d; decide
    have a1 := mul_bound a₀ (geom_le (by omega : 74 ≤ u) (by decide) (a+1))
    have a2 := mul_bound a1 (geom_le (by omega : 74 ≤ t) (by decide) (b+1))
    have a3 := mul_bound a2 (geom_le (by omega : 74 ≤ s) (by decide) (c+1))
    have a4 := mul_bound a3 (geom_le (by omega : 74 ≤ r) (by decide) (h+1))
    have a5 := mul_bound a4 (geom_le (by omega : 74 ≤ p) (by decide) (i+1))
    have a6 := mul_bound a5 (geom_le (by omega : 74 ≤ q) (by decide) (j+1))
    have a7 := mul_bound a6 (geom_le (by omega : 74 ≤ w) (by decide) (l+1))
    have a8 := mul_bound a7 (geom_le (by omega : 74 ≤ v) (by decide) (m+1))
    omega
  have h1 := lift_first hu ul₁ uu low a
  have ct := (coprime_step hu ht (by omega) (core_coprime d ht (by omega)) (a+1))
  have cs := (coprime_step ht hs₀ (by omega) (coprime_step hu hs₀ (by omega) (core_coprime d hs₀ (by omega)) (a+1)) (b+1))
  have cr := (coprime_step hs₀ hr (by omega) (coprime_step ht hr (by omega) (coprime_step hu hr (by omega) (core_coprime d hr (by omega)) (a+1)) (b+1)) (c+1))
  have cp := (coprime_step hr hp (by omega) (coprime_step hs₀ hp (by omega) (coprime_step ht hp (by omega) (coprime_step hu hp (by omega) (core_coprime d hp (by omega)) (a+1)) (b+1)) (c+1)) (h+1))
  have cq := (coprime_step hp hq (by omega) (coprime_step hr hq (by omega) (coprime_step hs₀ hq (by omega) (coprime_step ht hq (by omega) (coprime_step hu hq (by omega) (core_coprime d hq (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1))
  have cw := (coprime_step hq hw₀ (by omega) (coprime_step hp hw₀ (by omega) (coprime_step hr hw₀ (by omega) (coprime_step hs₀ hw₀ (by omega) (coprime_step ht hw₀ (by omega) (coprime_step hu hw₀ (by omega) (core_coprime d hw₀ (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1))
  have cv := (coprime_step hw₀ hv (by omega) (coprime_step hq hv (by omega) (coprime_step hp hv (by omega) (coprime_step hr hv (by omega) (coprime_step hs₀ hv (by omega) (coprime_step ht hv (by omega) (coprime_step hu hv (by omega) (core_coprime d hv (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1)) (l+1))
  have lm₀ : 180 ≤ 180*5^d := Nat.le_mul_of_pos_right _ (by positivity)
  have lm1 := Nat.mul_le_mul lm₀ (ul₁.trans (first_power (i:=a) hu))
  have h2 := lift h1 ht ct (by omega) (b+1)
  have lm2 := Nat.mul_le_mul lm1 ((by omega : 19 ≤ t).trans (first_power (i:=b) ht))
  have h3 := lift h2 hs₀ cs (by omega) (c+1)
  have lm3 := Nat.mul_le_mul lm2 ((by omega : 21 ≤ s).trans (first_power (i:=c) hs₀))
  have h4 := lift h3 hr cr (by omega) (h+1)
  have lm4 := Nat.mul_le_mul lm3 ((by omega : 23 ≤ r).trans (first_power (i:=h) hr))
  have h5 := lift h4 hp cp (by omega) (i+1)
  have lm5 := Nat.mul_le_mul lm4 ((by omega : 25 ≤ p).trans (first_power (i:=i) hp))
  have h6 := lift h5 hq cq (by omega) (j+1)
  have lm6 := Nat.mul_le_mul lm5 ((by omega : 27 ≤ q).trans (first_power (i:=j) hq))
  have h7 := lift h6 hw₀ cw (by omega) (l+1)
  have lm7 := Nat.mul_le_mul lm6 ((by omega : 29 ≤ w).trans (first_power (i:=l) hw₀))
  have h8 := lift h7 hv cv (by omega) (m+1)
  exact h8

private theorem amgm_lower {n : ℕ} (hn : n ≠ 0) (f : Fin n → ℝ)
    (hf : ∀ i, 0 < f i) {d : ℝ}
    (hp : (∏ i, f i)*d^n < (n:ℝ)^n) : d < ∑ i, (f i)⁻¹ := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin n => 1) (fun i => (f i)⁻¹)
    (by simp) (by simpa using np) (fun i _ => (inv_pos.mpr (hf i)).le)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul,
      Real.rpow_one, prod_inv_distrib] at h
  have fp := Finset.prod_pos (s := Finset.univ) (f := f) (fun i _ => hf i)
  by_contra! low
  have hi := pow_le_pow_left₀ (Real.rpow_nonneg ((inv_pos.mpr fp).le) _) (h.trans (div_le_div_of_nonneg_right low np.le)) n
  rw [Real.rpow_inv_natCast_pow (inv_pos.mpr fp).le hn, div_pow, inv_eq_one_div] at hi
  rw [div_le_div_iff₀ fp (pow_pos np _), one_mul, mul_comm] at hi
  exact hp.not_ge hi

private theorem amgm8 {u t s r p q w v : ℕ}
    (u₀ : 0 < u) (t₀ : 0 < t) (s₀ : 0 < s) (r₀ : 0 < r) (p₀ : 0 < p) (q₀ : 0 < q) (w₀ : 0 < w) (v₀ : 0 < v)
    (hs : 50625*u*t*s*r*p*q*w*v < 10^21) :
    (72/1000:ℝ) < (u:ℝ)⁻¹ + (t:ℝ)⁻¹ + (s:ℝ)⁻¹ + (r:ℝ)⁻¹ + (p:ℝ)⁻¹ + (q:ℝ)⁻¹ + (w:ℝ)⁻¹ + (v:ℝ)⁻¹ := by
  let f : Fin 8 → ℝ := ![u, t, s, r, p, q, w, v]
  have fp : ∀ i, 0 < f i := by
    intro i
    fin_cases i <;> simp [f] <;> positivity
  have hs' : 50625*(u:ℝ)*t*s*r*p*q*w*v < (10:ℝ)^21 := by exact_mod_cast hs
  have hp : (∏ i, f i)*(72/1000:ℝ)^8 < (8:ℝ)^8 := by
    simp [Fin.prod_univ_succ, f]
    linarith only [hs']
  have he := amgm_lower (by decide : 8 ≠ 0) f fp hp
  simp [Fin.sum_univ_succ, f] at he
  linarith only [he]

private theorem amgm9 {u t s r p q w v : ℕ}
    (u₀ : 0 < u) (t₀ : 0 < t) (s₀ : 0 < s) (r₀ : 0 < r) (p₀ : 0 < p) (q₀ : 0 < q) (w₀ : 0 < w) (v₀ : 0 < v)
    (hs : 2025*u*u*t*s*r*p*q*w*v < 10^21) :
    (81/1000:ℝ) < (u:ℝ)⁻¹ + (t:ℝ)⁻¹ + (s:ℝ)⁻¹ + (r:ℝ)⁻¹ + (p:ℝ)⁻¹ + (q:ℝ)⁻¹ + (w:ℝ)⁻¹ + (v:ℝ)⁻¹ := by
  let f : Fin 9 → ℝ := ![2*u, 2*u, t, s, r, p, q, w, v]
  have fp : ∀ i, 0 < f i := by
    intro i
    fin_cases i <;> simp [f] <;> positivity
  have hs' : 2025*(u:ℝ)*u*t*s*r*p*q*w*v < (10:ℝ)^21 := by exact_mod_cast hs
  have hp : (∏ i, f i)*(81/1000:ℝ)^9 < (9:ℝ)^9 := by
    simp [Fin.prod_univ_succ, f]
    linarith only [hs']
  have he := amgm_lower (by decide : 9 ≠ 0) f fp hp
  simp [Fin.sum_univ_succ, f, mul_inv_rev] at he
  linarith only [he]

private theorem geom_prev {p : ℕ} (i : ℕ) : p^i ≤ geom p i := by
  cases i with
  | zero => simp [geom]
  | succ k => rw [geom]; omega

private theorem add_ratio {x y p : ℕ} {z : ℝ} (a b : ℕ) (i : ℕ)
    (hp : 0 < p) (hz : 0 ≤ z) (h : (a:ℝ)*x*(1+z) ≤ b*(y:ℝ)) :
    (a:ℝ)*(↑(x*p^(i+1)):ℝ)*(1+(z+(p:ℝ)⁻¹)) ≤ b*(↑(y*geom p (i+1)):ℝ) := by
  have h0 : (a:ℝ)*x ≤ b*(y:ℝ) := by
    exact le_trans (le_mul_of_one_le_right (by positivity) (by linarith : (1:ℝ) ≤ 1+z)) h
  have h1 := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (p:ℝ)^(i+1))
  have h2 := mul_le_mul h0 (show (p:ℝ)^i ≤ geom p i by exact_mod_cast geom_prev i) (by positivity) (by positivity)
  have pn : (p:ℝ) ≠ 0 := by positivity
  rw [geom]
  push_cast
  rw [pow_succ] at h1 ⊢
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ p),
    mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ p),h1,h2]

set_option maxHeartbeats 800000 in
private theorem total_ratio {d a b c h i j l m u t s r p q w v : ℕ} {A B : ℕ}
    (u₀ : 0 < u) (t₀ : 0 < t) (s₀ : 0 < s) (r₀ : 0 < r) (p₀ : 0 < p) (q₀ : 0 < q) (w₀ : 0 < w) (v₀ : 0 < v)
    (lo : A*core d ≤ B*(121*geom 5 (d+1))) :
    (A:ℝ)*(↑(core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1)):ℝ)*(1+((u:ℝ)⁻¹ + (t:ℝ)⁻¹ + (s:ℝ)⁻¹ + (r:ℝ)⁻¹ + (p:ℝ)⁻¹ + (q:ℝ)⁻¹ + (w:ℝ)⁻¹ + (v:ℝ)⁻¹)) ≤ B*(↑((121*geom 5 (d+1))*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)*geom v (m+1)):ℝ) := by
  have h0 : (A:ℝ)*↑(core d)*(1+0) ≤ B*(↑(121*geom 5 (d+1)):ℝ) := by
    rw [add_zero,mul_one]; exact_mod_cast lo
  have h1 := add_ratio A B a u₀ (by positivity) h0
  have h2 := add_ratio A B b t₀ (by positivity) h1
  have h3 := add_ratio A B c s₀ (by positivity) h2
  have h4 := add_ratio A B h r₀ (by positivity) h3
  have h5 := add_ratio A B i p₀ (by positivity) h4
  have h6 := add_ratio A B j q₀ (by positivity) h5
  have h7 := add_ratio A B l w₀ (by positivity) h6
  have h8 := add_ratio A B m v₀ (by positivity) h7
  simpa only [zero_add] using h8

private theorem too_large {a b n : ℕ} {z r : ℝ} (hn : 10000 ≤ n)
    (hz : r < z) (ha : 0 < a)
    (h : (a:ℝ)*n*(1+z) ≤ b*(↑(2*n+2):ℝ))
    (bad : (b:ℝ)*(2+(2/10000:ℝ)) ≤ a*(1+r)) : False := by
  have np : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  have bl := mul_le_mul_of_nonneg_right bad (by positivity : (0:ℝ) ≤ n)
  have nl := mul_le_mul_of_nonneg_left np (by positivity : (0:ℝ) ≤ b)
  have zz := mul_lt_mul_of_pos_left hz (mul_pos ap (by linarith : (0:ℝ) < n))
  push_cast at h
  linarith only [bl,nl,zz,h]

set_option maxHeartbeats 650000 in
private theorem ruled {d a b c h i j l m u t s r p q w v : ℕ}
    (u₀ : 0 < u) (t₀ : 0 < t) (s₀ : 0 < s) (r₀ : 0 < r) (p₀ : 0 < p) (q₀ : 0 < q) (w₀ : 0 < w) (v₀ : 0 < v)
    (hn : 10000 ≤ core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1))
    (eq : (121*geom 5 (d+1))*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)*geom v (m+1) = 2*(core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1))+2)
    (hi : (3 ≤ d ∧ 50625*u*t*s*r*p*q*w*v < 10^21) ∨
          (1 ≤ d ∧ 2025*u*u*t*s*r*p*q*w*v < 10^21)) : False := by
  rcases hi with ⟨hd,small⟩|⟨hd,small⟩
  · have ratio := total_ratio (d:=d) (a:=a) (b:=b) (c:=c) (h:=h) (i:=i) (j:=j) (l:=l) (m:=m)
      u₀ t₀ s₀ r₀ p₀ q₀ w₀ v₀ (core_ratio hd)
    rw [eq] at ratio
    exact too_large hn (amgm8 u₀ t₀ s₀ r₀ p₀ q₀ w₀ v₀ small) (by decide) ratio (by norm_num [geom,core])
  · have ratio := total_ratio (d:=d) (a:=a) (b:=b) (c:=c) (h:=h) (i:=i) (j:=j) (l:=l) (m:=m)
      u₀ t₀ s₀ r₀ p₀ q₀ w₀ v₀ (core_ratio hd)
    rw [eq] at ratio
    exact too_large hn (amgm9 u₀ t₀ s₀ r₀ p₀ q₀ w₀ v₀ small) (by decide) ratio (by norm_num [geom,core])

private theorem size_eq {d a b c h i j l m u t s r p q w v : ℕ} :
    core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1) = 405*u*t*s*r*p*q*w*v*(5^d*(u^a*t^b*s^c*r^h*p^i*q^j*w^l*v^m)) := by
  unfold core
  ring

private theorem large_extra {u p : ℕ} (i : ℕ) (ul : 1 ≤ u) (h : u ≤ p) :
    i = 0 ∨ u ≤ p^i := by
  by_cases e : i = 0
  · exact Or.inl e
  · exact Or.inr (h.trans (by simpa using Nat.pow_le_pow_right (ul.trans h) (show 1 ≤ i by omega)))

private theorem append_extra {u p q : ℕ} {A B : Prop}
    (hp : A ∨ u ≤ p) (hq : B ∨ u ≤ q) (pp : 0 < p) (qp : 0 < q) :
    (A ∧ B) ∨ u ≤ p*q := by
  rcases hp with h|h
  · rcases hq with g|g
    · exact Or.inl ⟨h,g⟩
    · exact Or.inr (g.trans (Nat.le_mul_of_pos_left _ pp))
  · exact Or.inr (h.trans (Nat.le_mul_of_pos_right _ qp))

private theorem pair_mod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pl : 15 ≤ p) (ql : 15 ≤ q) :
    ((p+1)*(q+1))%3 = 0 ∨ ((p+1)*(q+1))%3 = 1 := by
  have np : ¬ 3 ∣ p := fun h => (by omega : 3 < p).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h)
  have nq : ¬ 3 ∣ q := fun h => (by omega : 3 < q).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h)
  rw [Nat.mul_mod]
  rcases (by omega : (p+1)%3 = 0 ∨ (p+1)%3 = 2) with h|h <;>
    rcases (by omega : (q+1)%3 = 0 ∨ (q+1)%3 = 2) with g|g <;> rw [h,g] <;> decide

private theorem combine_mod {p q : ℕ} (hp : p%3 = 0 ∨ p%3 = 1) (hq : q%3 = 0 ∨ q%3 = 1) :
    (p*q)%3 = 0 ∨ (p*q)%3 = 1 := by
  rw [Nat.mul_mod]
  rcases hp with h|h <;> rcases hq with g|g <;> rw [h,g] <;> decide

private theorem geom_single (u : ℕ) : geom u (0+1) = u+1 := by simp [geom,add_comm]

private theorem simple_mod {u t s r p q w v : ℕ}
    (hu : u.Prime) (ul : 15 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t)
    (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hv : v.Prime) (wv : w+2 ≤ v)
    : (121*geom 5 (1+1)*(u+1)*(t+1)*(s+1)*(r+1)*(p+1)*(q+1)*(w+1)*(v+1))%3 ≠ 2 := by
  have h0 : (121*geom 5 (1+1))%3 = 0 ∨ (121*geom 5 (1+1))%3 = 1 := by decide
  have h1 := combine_mod h0 (pair_mod hu ht (by omega) (by omega))
  have h2 := combine_mod h1 (pair_mod hs₀ hr (by omega) (by omega))
  have h3 := combine_mod h2 (pair_mod hp hq (by omega) (by omega))
  have h4 := combine_mod h3 (pair_mod hw₀ hv (by omega) (by omega))
  simp only [← mul_assoc] at h4
  omega

set_option maxHeartbeats 920000 in
private theorem no_two {d a b c h i j l m u t s r p q w v : ℕ}
    (hu : u.Prime) (ul : 15 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t)
    (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hv : v.Prime) (wv : w+2 ≤ v)
    (hn : 10000 ≤ core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1)) (hs : core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1) < 10^21)
    (neq : 3 ∣ core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1))
    (eq : (121*geom 5 (d+1))*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)*geom v (m+1) = 2*(core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1))+2) : False := by
  have u₀ := hu.pos
  have t₀ := ht.pos
  have s₀ := hs₀.pos
  have r₀ := hr.pos
  have p₀ := hp.pos
  have q₀ := hq.pos
  have w₀ := hw₀.pos
  have v₀ := hv.pos
  have h3 : ¬ 3 ∣ geom 5 (d+1) := by
    intro g
    have : 3 ∣ (121*geom 5 (d+1))*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)*geom v (m+1) :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right g _) _) _) _) _) _) _) _) _)
    omega
  have de : d = 1 ∨ 3 ≤ d := by
    have ne0 : d ≠ 0 := by rintro rfl; revert h3; decide
    have ne2 : d ≠ 2 := by rintro rfl; revert h3; decide
    omega
  have less : 405*u*t*s*r*p*q*w*v*(5^d*(u^a*t^b*s^c*r^h*p^i*q^j*w^l*v^m)) < 10^21 := by
    rw [← size_eq]; exact hs
  rcases de with rfl|big
  · have lb0 := large_extra a u₀ (by omega : u ≤ u)
    have lb1 := append_extra lb0 (large_extra b u₀ (by omega : u ≤ t)) (by positivity) (by positivity)
    have lb2 := append_extra lb1 (large_extra c u₀ (by omega : u ≤ s)) (by positivity) (by positivity)
    have lb3 := append_extra lb2 (large_extra h u₀ (by omega : u ≤ r)) (by positivity) (by positivity)
    have lb4 := append_extra lb3 (large_extra i u₀ (by omega : u ≤ p)) (by positivity) (by positivity)
    have lb5 := append_extra lb4 (large_extra j u₀ (by omega : u ≤ q)) (by positivity) (by positivity)
    have lb6 := append_extra lb5 (large_extra l u₀ (by omega : u ≤ w)) (by positivity) (by positivity)
    have lb7 := append_extra lb6 (large_extra m u₀ (by omega : u ≤ v)) (by positivity) (by positivity)
    rcases lb7 with ⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩|extra
    · have eq' := congrArg (· % 3) eq
      simp only [geom_single] at eq'
      have hmod := simple_mod hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw hv wv
      omega
    · refine ruled hu.pos ht.pos hs₀.pos hr.pos hp.pos hq.pos hw₀.pos hv.pos hn eq (Or.inr ⟨by decide, ?_⟩)
      refine lt_of_le_of_lt ?_ less
      rw [show 2025*u*u*t*s*r*p*q*w*v = 405*u*t*s*r*p*q*w*v*(5^1*u) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ extra)
  · refine ruled hu.pos ht.pos hs₀.pos hr.pos hp.pos hq.pos hw₀.pos hv.pos hn eq (Or.inl ⟨big,?_⟩)
    refine lt_of_le_of_lt ?_ less
    rw [show 50625*u*t*s*r*p*q*w*v = 405*u*t*s*r*p*q*w*v*5^3 by ring]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0 < 5) big).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))

private theorem prev_odd {p y a : ℕ} (hp : p.Prime) (pl : 15 ≤ p)
    (h : ¬ 2 ∣ y*geom p (a+1)) : ¬2 ∣ y ∧ 17^2 ≤ p^(a+1) := by
  refine ⟨fun dv => h (dvd_mul_of_dvd_left dv _), ?_⟩
  have hn : a ≠ 0 := by
    rintro rfl
    apply h
    apply dvd_mul_of_dvd_right
    rw [geom_single]
    obtain ⟨b,rfl⟩ := hp.odd_of_ne_two (by omega)
    omega
  have pp : 17 ≤ p := by
    have h15 : p ≠ 15 := by rintro rfl; revert hp; decide
    have h16 : p ≠ 16 := by rintro rfl; revert hp; decide
    omega
  exact (Nat.pow_le_pow_left pp 2).trans (Nat.pow_le_pow_right hp.pos (by omega))

private theorem even_sigma {d a b c h i j l m u t s r p q w v : ℕ}
    (hu : u.Prime) (ul : 15 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t)
    (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hv : v.Prime) (wv : w+2 ≤ v)
    (hs : core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1) < 10^21) :
    2 ∣ (121*geom 5 (d+1))*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)*geom v (m+1) := by
  by_contra h8
  obtain ⟨h7,l7⟩ := prev_odd hv (by omega) h8
  obtain ⟨h6,l6⟩ := prev_odd hw₀ (by omega) h7
  obtain ⟨h5,l5⟩ := prev_odd hq (by omega) h6
  obtain ⟨h4,l4⟩ := prev_odd hp (by omega) h5
  obtain ⟨h3,l3⟩ := prev_odd hr (by omega) h4
  obtain ⟨h2,l2⟩ := prev_odd hs₀ (by omega) h3
  obtain ⟨h1,l1⟩ := prev_odd ht (by omega) h2
  obtain ⟨_,l0⟩ := prev_odd hu (by omega) h1
  have base : 405 ≤ core d := Nat.mul_le_mul_left (3^4) (first_power (i:=d) (by decide : Nat.Prime 5))
  exact hs.not_ge (le_trans (by decide : 10^21 ≤ 405*17^2*17^2*17^2*17^2*17^2*17^2*17^2*17^2)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base l0) l1) l2) l3) l4) l5) l6) l7))

private theorem prime_cop {p : ℕ} (hp : p.Prime) (pl : 15 ≤ p) (e : ℕ) : Nat.Coprime 11 (p^e) := by
  apply Nat.Coprime.pow_right
  refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr ?_
  intro h
  exact (by omega : 11 < p).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h)

set_option maxHeartbeats 740000 in
private theorem excess_ok {d a b c h i j l m u t s r p q w v : ℕ} {z : ℕ}
    (hu : u.Prime) (ul : 15 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t)
    (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hv : v.Prime) (wv : w+2 ≤ v)
    (hn : 10000 ≤ core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1)) (hs : core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1) < 10^21)
    (nd : 3 ∣ core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1))
    (eq : (121*geom 5 (d+1))*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)*geom v (m+1) = 2*(core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1))+z) : allowed (decide (d=0)) z := by
  by_cases small : d = 0
  · simp only [allowed,small,decide_true,if_true]
    left
    have g : 3 ∣ 121*geom 5 (d+1) := by subst d; decide
    have ds : 3 ∣ (121*geom 5 (d+1))*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)*geom v (m+1) :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left g _) _) _) _) _) _) _) _)
    omega
  · simp only [allowed,decide_eq_true_eq,small,if_false]
    have h2 : z ≠ 2 := by
      rintro rfl
      exact no_two hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw hv wv hn hs nd eq
    have ev := even_sigma hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw hv wv hs
    have c0 : Nat.Coprime 11 (core d) := Nat.Coprime.mul_right (by decide : Nat.Coprime 11 (3^4))
      ((by decide : Nat.Coprime 11 5).pow_right (d+1))
    have c1 := c0.mul_right (prime_cop hu (by omega) (a+1))
    have c2 := c1.mul_right (prime_cop ht (by omega) (b+1))
    have c3 := c2.mul_right (prime_cop hs₀ (by omega) (c+1))
    have c4 := c3.mul_right (prime_cop hr (by omega) (h+1))
    have c5 := c4.mul_right (prime_cop hp (by omega) (i+1))
    have c6 := c5.mul_right (prime_cop hq (by omega) (j+1))
    have c7 := c6.mul_right (prime_cop hw₀ (by omega) (l+1))
    have c8 := c7.mul_right (prime_cop hv (by omega) (m+1))
    have n11 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mp c8
    have ds : 11 ∣ (121*geom 5 (d+1))*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)*geom v (m+1) :=
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 11 ∣ 121) _) _) _) _) _) _) _) _) _)
    omega

set_option maxHeartbeats 1000000 in
private theorem not_weird {d a b c h i j l m u t s r p q w v : ℕ}
    (hu : u.Prime) (ul : 15 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t)
    (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hv : v.Prime) (wv : w+2 ≤ v)
    (hs : core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1) < 10^21)
    (hw : Nat.Weird (core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1)))
    (hd : ∀ x ∈ (core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1)).properDivisors, x.Deficient) : False := by
  let n := core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1)
  have u₀ := hu.pos
  have t₀ := ht.pos
  have s₀ := hs₀.pos
  have r₀ := hr.pos
  have p₀ := hp.pos
  have q₀ := hq.pos
  have w₀ := hw₀.pos
  have v₀ := hv.pos
  have ul₁ : 17 ≤ u := by
    have h15 : u ≠ 15 := by rintro rfl; revert hu; decide
    have h16 : u ≠ 16 := by rintro rfl; revert hu; decide
    omega
  have dv : 405*u*t*s*r*p*q*w*v ∣ n := by
    unfold n
    rw [size_eq]; exact dvd_mul_right ..
  have le := Nat.le_of_dvd hw.pos dv
  have hn : 10000 ≤ n := le_trans (le_trans (by decide : 10000 ≤ 405*17*19*21*23*25*27*29*31)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 405) (by omega : 17 ≤ u)) (by omega : 19 ≤ t)) (by omega : 21 ≤ s)) (by omega : 23 ≤ r)) (by omega : 25 ≤ p)) (by omega : 27 ≤ q)) (by omega : 29 ≤ w)) (by omega : 31 ≤ v))) le
  have nd : 3 ∣ n := by
    apply dvd_trans _ dv
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 3 ∣ 405) _
  have cu := (core_coprime d hu (by omega))
  have ct := (coprime_step hu ht (by omega) (core_coprime d ht (by omega)) (a+1))
  have cs := (coprime_step ht hs₀ (by omega) (coprime_step hu hs₀ (by omega) (core_coprime d hs₀ (by omega)) (a+1)) (b+1))
  have cr := (coprime_step hs₀ hr (by omega) (coprime_step ht hr (by omega) (coprime_step hu hr (by omega) (core_coprime d hr (by omega)) (a+1)) (b+1)) (c+1))
  have cp := (coprime_step hr hp (by omega) (coprime_step hs₀ hp (by omega) (coprime_step ht hp (by omega) (coprime_step hu hp (by omega) (core_coprime d hp (by omega)) (a+1)) (b+1)) (c+1)) (h+1))
  have cq := (coprime_step hp hq (by omega) (coprime_step hr hq (by omega) (coprime_step hs₀ hq (by omega) (coprime_step ht hq (by omega) (coprime_step hu hq (by omega) (core_coprime d hq (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1))
  have cw := (coprime_step hq hw₀ (by omega) (coprime_step hp hw₀ (by omega) (coprime_step hr hw₀ (by omega) (coprime_step hs₀ hw₀ (by omega) (coprime_step ht hw₀ (by omega) (coprime_step hu hw₀ (by omega) (core_coprime d hw₀ (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1))
  have cv := (coprime_step hw₀ hv (by omega) (coprime_step hq hv (by omega) (coprime_step hp hv (by omega) (coprime_step hr hv (by omega) (coprime_step hs₀ hv (by omega) (coprime_step ht hv (by omega) (coprime_step hu hv (by omega) (core_coprime d hv (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1)) (l+1))
  have fact : ∑ x ∈ n.divisors, x =
      (121*geom 5 (d+1))*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)*geom v (m+1) := by
    unfold n
    rw [(cv.pow_right (m+1)).sum_divisors_mul,
        (cw.pow_right (l+1)).sum_divisors_mul,
        (cq.pow_right (j+1)).sum_divisors_mul,
        (cp.pow_right (i+1)).sum_divisors_mul,
        (cr.pow_right (h+1)).sum_divisors_mul,
        (cs.pow_right (c+1)).sum_divisors_mul,
        (ct.pow_right (b+1)).sum_divisors_mul,
        (cu.pow_right (a+1)).sum_divisors_mul,
        geom_eq hu, geom_eq ht, geom_eq hs₀, geom_eq hr, geom_eq hp, geom_eq hq, geom_eq hw₀, geom_eq hv,core_sum]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have ab : 2*n < ∑ x ∈ n.divisors, x := by omega
  rw [fact] at ab
  have cov := scale hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw hv wv ul₁ (le.trans_lt hs) ab
  have bound : z+1 ≤ 180*5^d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^(m+1) := by
    have pos : 0 < core d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) := by unfold core; positivity
    have ub := upper pos hv cv hd excess
    unfold core at ub
    refine ub.trans ?_
    calc
      _ = (2*405)*(5^d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^m) := by ring
      _ ≤ (180*v)*(5^d*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)*v^m) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have ok := excess_ok hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw hv wv hn hs nd (fact.symm.trans excess)
  obtain ⟨T,hT,eT⟩ := cov (z+1) bound ok
  apply hw.2
  refine ⟨hw.pos,n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  change (∑ x ∈ n.properDivisors \ T, x) + ∑ x ∈ T, x = ∑ x ∈ n.properDivisors, x at hh
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,true) :: L) xs) :
    ∃ ys, xs = (p,t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show t = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,false) :: L) xs) :
    ∃ e ys, xs = (p,e+t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : t ≤ i := hf.2.2.1
  exact ⟨i-t, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private def after (ys : List (ℕ × ℕ)) (cutoff : ℕ) :=
  ys.foldr (fun x rest k =>
    k ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) cutoff

private def excludes (zs : List (ℕ × ℕ)) :=
  ((∀ x ∈ zs, x.1.Prime) ∧ zs.Pairwise (fun x y => x.1 < y.1)) →
  let n := (zs.map fun (p,e) => p ^ e).prod
  n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def closes (ss : List (ℕ × ℕ × Bool)) (k a : ℕ) :=
  ∀ xs ys : List (ℕ × ℕ), List.Forall₂ Fits ss xs ∧ after ys k ∧ ys.length = a → excludes (xs ++ ys)

end OMA.OddWeird405

open OMA.OddWeird405

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  change closes [(3,4,true),(5,1,false)] 15 8
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨u,a⟩,ys,rfl,len₅⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨t,b⟩,ys,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₅
  obtain ⟨⟨s,c⟩,ys,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨r,h⟩,ys,rfl,len₂⟩ := List.length_eq_succ_iff.mp len₃
  obtain ⟨⟨p,i⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp len₂
  obtain ⟨⟨q,j⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨w,l⟩,⟨v,m⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨ul, _, hu, _, ha, ut, _, ht, _, hb, ts, _, hs₀, _, hc, sr, _, hr, _, hh,
      rp, _, hp, _, hi, pq, _, hq, _, hj, qw, _, hw₀, _, hl, wv, _, hv, _, hm, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨d,_,rfl,hx₂⟩ := free_slot hx₁
  obtain rfl := List.forall₂_nil_left_iff.mp hx₂
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw hv wv (d:=d)
    (a:=a) (b:=b) (c:=c) (h:=h) (i:=i) (j:=j) (l:=l) (m:=m) hs hw hd
