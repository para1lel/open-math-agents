import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- For a primitive abundant number containing 3²·5·11, at least one
of 5 and 11 occurs just once. Otherwise, removing the largest prime
and lowering all other powers gives a deficient divisor. Applying that
test successively to ordered prefixes forces the product above 10²¹.
Thus the excess is divisible by 3. The proper divisors of 495 cover
[0,330] apart from 2,7,22. Lift that same interval, with the same three
exceptions, over extra 5 or 11 powers and all seven free prime powers.
The bound from deleting a single copy of the largest prime keeps the
excess inside the resulting interval. Take the complementary subset. -/

namespace OMA.OddWeird511
open Finset

private def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → z ≠ 2 → z ≠ 7 → z ≠ 22 → ∃ T ⊆ A, ∑ x ∈ T, x = z

private theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d+22 ≤ n) : Covers (insert d A) (n + d) := by
  intro z hi h2 h7 h22
  by_cases hz : z ≤ n
  · obtain ⟨T,ht,e⟩ := h z hz h2 h7 h22
    exact ⟨T,ht.trans (subset_insert ..),e⟩
  obtain ⟨T,ht,e⟩ := h (z-d) (by omega) (by omega) (by omega) (by omega)
  refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
  rw [sum_insert (fun hx => hd (ht hx)), e]
  omega

private theorem lift {A p n : ℕ} (ha : Covers A.properDivisors n)
    (hp : p.Prime) (hc : A.Coprime p) (gap : 2*p+22 ≤ n) (i : ℕ) :
    Covers (A*p^i).properDivisors (n*p^i) := by
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro z hi h2 h7 h22
    have sub : A.properDivisors ⊆ (A*p^i*p).properDivisors := by
      intro d hd
      obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨(a.trans (dvd_mul_right ..)).trans (dvd_mul_right ..),
        b.trans_le ((Nat.le_mul_of_pos_right _ (pow_pos hp.pos i)).trans (Nat.le_mul_of_pos_right _ hp.pos))⟩
    by_cases hz : z ≤ n
    · obtain ⟨T,hT,eT⟩ := ha z hz h2 h7 h22
      exact ⟨T,hT.trans sub,eT⟩
    let b := (z-23)/p
    let y := if b = 2 ∨ b = 7 ∨ b = 22 then b-1 else b
    have yt : y ≤ b ∧ b ≤ y+1 ∧ y ≠ 2 ∧ y ≠ 7 ∧ y ≠ 22 := by unfold y; split <;> omega
    have bh : b*p ≤ z-23 := Nat.div_mul_le_self _ _
    have bl : z-23 < b*p+p := Nat.lt_div_mul_add (a := z-23) hp.pos
    have yh := (Nat.mul_le_mul_right p yt.1).trans bh
    have yl := Nat.mul_le_mul_right p yt.2.1
    rw [add_mul, one_mul] at yl
    obtain ⟨T,hT,eT⟩ := ha (z-y*p) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨U,hU,eU⟩ := ih y (Nat.le_of_mul_le_mul_right (by omega) hp.pos) yt.2.2.1 yt.2.2.2.1 yt.2.2.2.2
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

private theorem first : Covers (495 : ℕ).properDivisors 330 := by
  have cert : ∀ z ∈ range 331, z ≠ 2 → z ≠ 7 → z ≠ 22 → possible seed z = true := by decide +kernel
  intro z hz h2 h7 h22
  obtain ⟨T,hT,eT⟩ := possible_sound (by decide : seed.Nodup) (cert z (mem_range.mpr (by omega)) h2 h7 h22)
  exact ⟨T,hT.trans (by decide +kernel),eT⟩

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 22 ≤ n) && growth (n+d) L

private theorem extend {L : List ℕ} {A : Finset ℕ} {n m : ℕ} (base : Covers A (n*m)) (mp : 0 < m)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d*m ∉ A) (ok : growth n L = true) :
    Covers (A ∪ (L.toFinset.image (· * m))) ((n+L.sum)*m) := by
  induction L generalizing A n with
  | nil => simpa using base
  | cons d L ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have t := Nat.mul_le_mul_right m ok.1
    rw [add_mul] at t
    have step : Covers (insert (d*m) A) ((n+d)*m) := by
      rw [add_mul]
      exact base.adjoin (dis d (by simp)) (by omega)
    have rest : ∀ x ∈ L, x*m ∉ insert (d*m) A := by
      intro x hx h
      rcases mem_insert.mp h with h | h
      · exact hn ((Nat.eq_of_mul_eq_mul_right mp h) ▸ hx)
      · exact dis x (by simp [hx]) h
    simpa only [List.toFinset_cons, image_insert, union_insert, insert_union,
      List.sum_cons, add_assoc] using ih step nd rest ok.2

private theorem initial {p : ℕ} (hp : p=5 ∨ p=11) (i : ℕ) :
    Covers (495*p^i).properDivisors (330*p^i) := by
  induction i with
  | zero => simpa using first
  | succ i ih =>
    let L : List ℕ := if p=5 then [25,75,225,275,825] else [121,363,605,1089,1815]
    have cert : L.Nodup ∧ (∀ x ∈ L, ¬x ∣ 495 ∧ x ∣ 495*p ∧ x < 495*p) ∧
        growth 330 L ∧ 330*p ≤ 330+L.sum := by
      unfold L
      rcases hp with rfl | rfl <;> decide +kernel
    have pp : 0 < p := by omega
    have mp := pow_pos pp i
    have dis : ∀ d ∈ L, d*p^i ∉ (495*p^i).properDivisors := by
      intro d hd h
      exact (cert.2.1 d hd).1 ((Nat.mul_dvd_mul_iff_right mp).mp (Nat.mem_properDivisors.mp h).1)
    have step := extend ih mp cert.1 dis cert.2.2.1
    intro z hi h2 h7 h22
    rw [pow_succ', ← mul_assoc] at hi ⊢
    obtain ⟨T,hT,eT⟩ := step z (hi.trans (Nat.mul_le_mul_right _ cert.2.2.2)) h2 h7 h22
    refine ⟨T,hT.trans (union_subset ?_ ?_),eT⟩
    · intro d hd
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
      rw [mul_right_comm (495:ℕ)]
      exact Nat.mem_properDivisors.mpr ⟨dv.trans (dvd_mul_right ..),lt.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨dv,lt⟩ := (cert.2.1 _ (List.mem_toFinset.mp hx)).2
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv _,Nat.mul_lt_mul_of_pos_right lt mp⟩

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

private theorem unit_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) : (m*p).Coprime q := by
  simpa using coprime_step hp hq pq cm 1

private theorem coprime495 {u : ℕ} (hu : u.Prime) (ul : 13 ≤ u) : (495 : ℕ).Coprime u := by
  change (3^2*5^1*11^1 : ℕ).Coprime u
  exact coprime_step (by decide : Nat.Prime 11) hu (by omega)
    (coprime_step (by decide : Nat.Prime 5) hu (by omega)
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h => (by omega : 3<u).ne ((Nat.prime_dvd_prime_iff_eq (by decide) hu).mp h)) |>.pow_left 2) 1) 1

private theorem coprime27225 {u : ℕ} (hu : u.Prime) (ul : 13 ≤ u) : (27225 : ℕ).Coprime u := by
  exact coprime_step (by decide : Nat.Prime 11) hu (by omega)
    (coprime_step (by decide : Nat.Prime 5) hu (by omega) (coprime495 hu ul) 1) 1

private theorem geom_one {q : ℕ} (hq : q.Prime) : ∑ x ∈ q.divisors, x = q+1 := by
  simpa [geom,add_comm] using geom_eq hq 1

private theorem lower {u n : ℕ} (hu : u.Prime) (ul : 13 ≤ u)
    (hd : ∀ x ∈ n.properDivisors, x.Deficient) (dv : 495*u ∣ n) (lt : 495*u < n) : 19 ≤ u := by
  have h := sigma_lt hd dv lt
  rw [(coprime495 hu ul).sum_divisors_mul, geom_one hu,
    show (∑ x ∈ (495:ℕ).divisors, x) = 936 by decide +kernel] at h
  have un : u ≠ 18 := fun e => by subst u; revert hu; decide
  omega

private theorem add_factor {x n d m y f : ℕ} (old : n*m ≤ x*d) (lo : y*(f+1) ≤ (y+1)*f) :
    n*y*(m*(f+1)) ≤ x*(y+1)*(d*f) := by
  rw [mul_mul_mul_comm n, mul_mul_mul_comm x]
  exact Nat.mul_le_mul old lo

private theorem ordered_factor {y f : ℕ} (h : y ≤ f) : y*(f+1) ≤ (y+1)*f := by
  rw [mul_add,add_mul,mul_one,one_mul]
  omega

private theorem push_factor {x n d m : ℕ} (old : n*m ≤ x*d) (y : ℕ) :
    n*y*m ≤ x*(y+1)*d := by
  rw [mul_right_comm n, mul_right_comm x]
  exact Nat.mul_le_mul old (Nat.le_succ y)

private theorem double_impossible {u t s r p q w : ℕ}
    (ut : u+2 ≤ t) (ts : t+2 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (lt : 53599*(u+1)*(t+1)*(s+1)*(r+1)*(p+1)*(q+1) < 2*(27225*u*t*s*r*p*q))
    (small : 27225*u*t*s*r*p*q*w < 10^21) : False := by
  have start : 27225*53599 ≤ 53599*27225 := by decide
  have u63 : 63 ≤ u := by
    by_contra! h
    have h0 := add_factor start (ordered_factor (by omega : u ≤ 62))
    have h1 := push_factor h0 t
    have h2 := push_factor h1 s
    have h3 := push_factor h2 r
    have h4 := push_factor h3 p
    have h5 := push_factor h4 q
    omega
  have t126 : 126 ≤ t := by
    by_contra! h
    have h0 := add_factor start (ordered_factor (by omega : u ≤ 125))
    have h1 := add_factor h0 (ordered_factor (by omega : t ≤ 125))
    have h2 := push_factor h1 s
    have h3 := push_factor h2 r
    have h4 := push_factor h3 p
    have h5 := push_factor h4 q
    omega
  by_cases u150 : 150 ≤ u
  · have t150 : 150 ≤ t := by omega
    have s189 : 189 ≤ s := by
      by_contra! h
      have h0 := add_factor start (ordered_factor (by omega : u ≤ 188))
      have h1 := add_factor h0 (ordered_factor (by omega : t ≤ 188))
      have h2 := add_factor h1 (ordered_factor (by omega : s ≤ 188))
      have h3 := push_factor h2 r
      have h4 := push_factor h3 p
      have h5 := push_factor h4 q
      omega
    have r252 : 252 ≤ r := by
      by_contra! h
      have h0 := add_factor start (ordered_factor (by omega : u ≤ 251))
      have h1 := add_factor h0 (ordered_factor (by omega : t ≤ 251))
      have h2 := add_factor h1 (ordered_factor (by omega : s ≤ 251))
      have h3 := add_factor h2 (ordered_factor (by omega : r ≤ 251))
      have h4 := push_factor h3 p
      have h5 := push_factor h4 q
      omega
    have p315 : 315 ≤ p := by
      by_contra! h
      have h0 := add_factor start (ordered_factor (by omega : u ≤ 314))
      have h1 := add_factor h0 (ordered_factor (by omega : t ≤ 314))
      have h2 := add_factor h1 (ordered_factor (by omega : s ≤ 314))
      have h3 := add_factor h2 (ordered_factor (by omega : r ≤ 314))
      have h4 := add_factor h3 (ordered_factor (by omega : p ≤ 314))
      have h5 := push_factor h4 q
      omega
    have q378 : 378 ≤ q := by
      by_contra! h
      have h0 := add_factor start (ordered_factor (by omega : u ≤ 377))
      have h1 := add_factor h0 (ordered_factor (by omega : t ≤ 377))
      have h2 := add_factor h1 (ordered_factor (by omega : s ≤ 377))
      have h3 := add_factor h2 (ordered_factor (by omega : r ≤ 377))
      have h4 := add_factor h3 (ordered_factor (by omega : p ≤ 377))
      have h5 := add_factor h4 (ordered_factor (by omega : q ≤ 377))
      omega
    have w378 : 378 ≤ w := by omega
    exact small.not_ge (le_trans (by decide : 10^21 ≤ 27225*150*150*189*252*315*378*378)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 27225) u150) t150) s189) r252) p315) q378) w378))
  have s200 : 200 ≤ s := by
    by_contra! h
    have h0 := add_factor start (ordered_factor (by omega : u ≤ 150))
    have h1 := add_factor h0 (ordered_factor (by omega : t ≤ 199))
    have h2 := add_factor h1 (ordered_factor (by omega : s ≤ 199))
    have h3 := push_factor h2 r
    have h4 := push_factor h3 p
    have h5 := push_factor h4 q
    omega
  have r300 : 300 ≤ r := by
    by_contra! h
    have h0 := add_factor start (ordered_factor (by omega : u ≤ 150))
    have h1 := add_factor h0 (ordered_factor (by omega : t ≤ 299))
    have h2 := add_factor h1 (ordered_factor (by omega : s ≤ 299))
    have h3 := add_factor h2 (ordered_factor (by omega : r ≤ 299))
    have h4 := push_factor h3 p
    have h5 := push_factor h4 q
    omega
  have p400 : 400 ≤ p := by
    by_contra! h
    have h0 := add_factor start (ordered_factor (by omega : u ≤ 150))
    have h1 := add_factor h0 (ordered_factor (by omega : t ≤ 399))
    have h2 := add_factor h1 (ordered_factor (by omega : s ≤ 399))
    have h3 := add_factor h2 (ordered_factor (by omega : r ≤ 399))
    have h4 := add_factor h3 (ordered_factor (by omega : p ≤ 399))
    have h5 := push_factor h4 q
    omega
  have q500 : 500 ≤ q := by
    by_contra! h
    have h0 := add_factor start (ordered_factor (by omega : u ≤ 150))
    have h1 := add_factor h0 (ordered_factor (by omega : t ≤ 499))
    have h2 := add_factor h1 (ordered_factor (by omega : s ≤ 499))
    have h3 := add_factor h2 (ordered_factor (by omega : r ≤ 499))
    have h4 := add_factor h3 (ordered_factor (by omega : p ≤ 499))
    have h5 := add_factor h4 (ordered_factor (by omega : q ≤ 499))
    omega
  have w500 : 500 ≤ w := by omega
  exact small.not_ge (le_trans (by decide : 10^21 ≤ 27225*63*126*200*300*400*500*500)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 27225) u63) t126) s200) r300) p400) q500) w500))

private theorem repeated {u t s r p q w n : ℕ}
    (hu : u.Prime) (ul : 13 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t)
    (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hn : 0 < n) (hd : ∀ x ∈ n.properDivisors, x.Deficient) (dv : 27225*u*t*s*r*p*q*w ∣ n)
    (hs : n < 10^21) : False := by
  have lt : 27225*u*t*s*r*p*q < 27225*u*t*s*r*p*q*w :=
    lt_mul_of_one_lt_right (by have := hu.pos; have := ht.pos; have := hs₀.pos; have := hr.pos; have := hp.pos; have := hq.pos; positivity) hw₀.one_lt
  have ub := Nat.le_of_dvd hn dv
  have h := sigma_lt hd ((dvd_mul_right ..).trans dv) (lt.trans_le ub)
  have cu := (coprime27225 hu (by omega))
  have ct := (unit_step hu ht (by omega) (coprime27225 ht (by omega)))
  have cs := (unit_step ht hs₀ (by omega) (unit_step hu hs₀ (by omega) (coprime27225 hs₀ (by omega))))
  have cr := (unit_step hs₀ hr (by omega) (unit_step ht hr (by omega) (unit_step hu hr (by omega) (coprime27225 hr (by omega)))))
  have cp := (unit_step hr hp (by omega) (unit_step hs₀ hp (by omega) (unit_step ht hp (by omega) (unit_step hu hp (by omega) (coprime27225 hp (by omega))))))
  have cq := (unit_step hp hq (by omega) (unit_step hr hq (by omega) (unit_step hs₀ hq (by omega) (unit_step ht hq (by omega) (unit_step hu hq (by omega) (coprime27225 hq (by omega)))))))
  have c : (∑ x ∈ (27225:ℕ).divisors, x) = 53599 := by
    rw [show (27225:ℕ) = 3^2*5^2*11^2 by decide]
    rw [Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^2*5^2) (11^2)),
        Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^2) (5^2))]
    decide +kernel
  rw [cq.sum_divisors_mul, cp.sum_divisors_mul, cr.sum_divisors_mul, cs.sum_divisors_mul, ct.sum_divisors_mul, cu.sum_divisors_mul,
    geom_one hu, geom_one ht, geom_one hs₀, geom_one hr, geom_one hp, geom_one hq, c] at h
  exact double_impossible ut ts sr rp pq qw h (ub.trans_lt hs)

set_option maxHeartbeats 800000 in
private theorem limits {u t s r p q w : ℕ} (ul : 19 ≤ u)
    (ut : u+2 ≤ t) (ts : t+2 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (hs : 495*u*t*s*r*p*q*w < 10^21) :
    u ≤ 420 ∧ t ≤ 740 ∧ s ≤ 1500 ∧ r ≤ 4500 ∧ p ≤ 25000 ∧ q ≤ 600000 ∧ w ≤ 11500000000 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 495*420*420*420*420*420*420*420)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 495) (by omega : 420 ≤ u)) (by omega : 420 ≤ t)) (by omega : 420 ≤ s)) (by omega : 420 ≤ r)) (by omega : 420 ≤ p)) (by omega : 420 ≤ q)) (by omega : 420 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 495*19*740*740*740*740*740*740)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 495) (by omega : 19 ≤ u)) (by omega : 740 ≤ t)) (by omega : 740 ≤ s)) (by omega : 740 ≤ r)) (by omega : 740 ≤ p)) (by omega : 740 ≤ q)) (by omega : 740 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 495*19*21*1500*1500*1500*1500*1500)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 495) (by omega : 19 ≤ u)) (by omega : 21 ≤ t)) (by omega : 1500 ≤ s)) (by omega : 1500 ≤ r)) (by omega : 1500 ≤ p)) (by omega : 1500 ≤ q)) (by omega : 1500 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 495*19*21*23*4500*4500*4500*4500)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 495) (by omega : 19 ≤ u)) (by omega : 21 ≤ t)) (by omega : 23 ≤ s)) (by omega : 4500 ≤ r)) (by omega : 4500 ≤ p)) (by omega : 4500 ≤ q)) (by omega : 4500 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 495*19*21*23*25*25000*25000*25000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 495) (by omega : 19 ≤ u)) (by omega : 21 ≤ t)) (by omega : 23 ≤ s)) (by omega : 25 ≤ r)) (by omega : 25000 ≤ p)) (by omega : 25000 ≤ q)) (by omega : 25000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 495*19*21*23*25*27*600000*600000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 495) (by omega : 19 ≤ u)) (by omega : 21 ≤ t)) (by omega : 23 ≤ s)) (by omega : 25 ≤ r)) (by omega : 27 ≤ p)) (by omega : 600000 ≤ q)) (by omega : 600000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 495*19*21*23*25*27*29*11500000000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 495) (by omega : 19 ≤ u)) (by omega : 21 ≤ t)) (by omega : 23 ≤ s)) (by omega : 25 ≤ r)) (by omega : 27 ≤ p)) (by omega : 29 ≤ q)) (by omega : 11500000000 ≤ w)))

private def core (d e : ℕ) := 3^2*5^(d+1)*11^(e+1)

private theorem core_eq (d e : ℕ) : core d e = 495*(5^d*11^e) := by
  unfold core
  ring

private theorem core_coprime (d e : ℕ) {u : ℕ} (hu : u.Prime) (ul : 13 ≤ u) : (core d e).Coprime u := by
  rw [core_eq]
  rw [← mul_assoc]
  exact coprime_step (by decide : Nat.Prime 11) hu (by omega)
    (coprime_step (by decide : Nat.Prime 5) hu (by omega) (coprime495 hu ul) d) e

private theorem initial_coverage {d e u : ℕ} (ho : d = 0 ∨ e = 0) (uu : u ≤ 420)
    (low : d = 0 → e = 0 → u ≤ 150) :
    Covers (core d e).properDivisors (330*(5^d*11^e)) ∧ 2*u+22 ≤ 330*(5^d*11^e) := by
  rw [core_eq]
  constructor
  · rcases ho with rfl | rfl
    · simpa using initial (Or.inr rfl) e
    · simpa using initial (Or.inl rfl) d
  · rcases Nat.eq_zero_or_pos d with rfl | h
    · rcases Nat.eq_zero_or_pos e with rfl | h
      · have := low rfl rfl
        simp only [pow_zero, one_mul]; omega
      · have hle := Nat.pow_le_pow_right (by decide : 0 < 11) (show 1 ≤ e by omega)
        simp only [pow_zero, one_mul]; omega
    · have hle := (Nat.pow_le_pow_right (by decide : 0 < 5) (show 1 ≤ d by omega)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 11) e))
      omega

private theorem core_sigma {d e : ℕ} (ho : d = 0 ∨ e = 0) :
    3 ∣ ∑ x ∈ (core d e).divisors, x := by
  unfold core
  rw [((Nat.Coprime.mul_left ((by decide : Nat.Coprime (3^2) 11))
      ((by decide : Nat.Coprime 5 11).pow_left (d+1))).pow_right (e+1)).sum_divisors_mul,
    ((by decide : Nat.Coprime (3^2) 5).pow_right (d+1)).sum_divisors_mul,
    geom_eq (by decide : Nat.Prime 11),geom_eq (by decide : Nat.Prime 5)]
  rcases ho with rfl | rfl
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
  · exact dvd_mul_of_dvd_right (by decide) _

private theorem core_cap {d e : ℕ} (h : d = 0) (h' : e = 0) :
    (∑ x ∈ (core d e).divisors, x) * 495 ≤ core d e * 936 := by
  subst d; subst e
  rw [core_eq]
  simp only [pow_zero,mul_one]
  decide +kernel

private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

set_option maxHeartbeats 600000 in
private theorem scale {d e a b c h i j l u t s r p q w : ℕ}
    (hu : u.Prime) (ul : 13 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t)
    (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (ho : d = 0 ∨ e = 0) (ul₁ : 19 ≤ u)
    (hs : 495*u*t*s*r*p*q*w < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) <
      (∑ x ∈ (core d e).divisors, x)*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) :
    Covers (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)).properDivisors
      (330*(5^d*11^e)*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) := by
  obtain ⟨uu,tu,su,ru,pu,qu,wu⟩ := limits ul₁ ut ts sr rp pq qw hs
  have ulow : d = 0 → e = 0 → u ≤ 150 := by
    intro hd he
    by_contra! huge
    have a₀ := core_cap hd he
    have a1 := mul_bound a₀ (geom_le (by omega : 150 ≤ u) (by decide) (a+1))
    have a2 := mul_bound a1 (geom_le (by omega : 150 ≤ t) (by decide) (b+1))
    have a3 := mul_bound a2 (geom_le (by omega : 150 ≤ s) (by decide) (c+1))
    have a4 := mul_bound a3 (geom_le (by omega : 150 ≤ r) (by decide) (h+1))
    have a5 := mul_bound a4 (geom_le (by omega : 150 ≤ p) (by decide) (i+1))
    have a6 := mul_bound a5 (geom_le (by omega : 150 ≤ q) (by decide) (j+1))
    have a7 := mul_bound a6 (geom_le (by omega : 150 ≤ w) (by decide) (l+1))
    omega
  obtain ⟨h₀,lo⟩ := initial_coverage ho uu ulow
  have cu := (core_coprime d e hu (by omega))
  have ct := (coprime_step hu ht (by omega) (core_coprime d e ht (by omega)) (a+1))
  have cs := (coprime_step ht hs₀ (by omega) (coprime_step hu hs₀ (by omega) (core_coprime d e hs₀ (by omega)) (a+1)) (b+1))
  have cr := (coprime_step hs₀ hr (by omega) (coprime_step ht hr (by omega) (coprime_step hu hr (by omega) (core_coprime d e hr (by omega)) (a+1)) (b+1)) (c+1))
  have cp := (coprime_step hr hp (by omega) (coprime_step hs₀ hp (by omega) (coprime_step ht hp (by omega) (coprime_step hu hp (by omega) (core_coprime d e hp (by omega)) (a+1)) (b+1)) (c+1)) (h+1))
  have cq := (coprime_step hp hq (by omega) (coprime_step hr hq (by omega) (coprime_step hs₀ hq (by omega) (coprime_step ht hq (by omega) (coprime_step hu hq (by omega) (core_coprime d e hq (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1))
  have cw := (coprime_step hq hw₀ (by omega) (coprime_step hp hw₀ (by omega) (coprime_step hr hw₀ (by omega) (coprime_step hs₀ hw₀ (by omega) (coprime_step ht hw₀ (by omega) (coprime_step hu hw₀ (by omega) (core_coprime d e hw₀ (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1))
  have lm₀ : 330 ≤ 330*(5^d*11^e) := Nat.le_mul_of_pos_right _ (by positivity)
  have h1 := lift h₀ hu cu lo (a+1)
  have lm1 := Nat.mul_le_mul lm₀ ((by omega : 19 ≤ u).trans (first_power (i:=a) hu))
  have h2 := lift h1 ht ct (by omega) (b+1)
  have lm2 := Nat.mul_le_mul lm1 ((by omega : 21 ≤ t).trans (first_power (i:=b) ht))
  have h3 := lift h2 hs₀ cs (by omega) (c+1)
  have lm3 := Nat.mul_le_mul lm2 ((by omega : 23 ≤ s).trans (first_power (i:=c) hs₀))
  have h4 := lift h3 hr cr (by omega) (h+1)
  have lm4 := Nat.mul_le_mul lm3 ((by omega : 25 ≤ r).trans (first_power (i:=h) hr))
  have h5 := lift h4 hp cp (by omega) (i+1)
  have lm5 := Nat.mul_le_mul lm4 ((by omega : 27 ≤ p).trans (first_power (i:=i) hp))
  have h6 := lift h5 hq cq (by omega) (j+1)
  have lm6 := Nat.mul_le_mul lm5 ((by omega : 29 ≤ q).trans (first_power (i:=j) hq))
  have h7 := lift h6 hw₀ cw (by omega) (l+1)
  exact h7

set_option maxHeartbeats 950000 in
private theorem not_weird {d e a b c h i j l u t s r p q w : ℕ}
    (hu : u.Prime) (ul : 13 ≤ u) (ht : t.Prime) (ut : u+2 ≤ t)
    (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hs : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (hw : Nat.Weird (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)))
    (hd : ∀ x ∈ (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)).properDivisors, x.Deficient) : False := by
  let n := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)
  have np : 0 < n := hw.pos
  have dc : 495 ∣ core d e := by rw [core_eq]; exact dvd_mul_right ..
  have dv : 495*u*t*s*r*p*q*w ∣ n :=
    (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul dc (dvd_pow_self u (by omega : a+1 ≠ 0))) (dvd_pow_self t (by omega : b+1 ≠ 0))) (dvd_pow_self s (by omega : c+1 ≠ 0))) (dvd_pow_self r (by omega : h+1 ≠ 0))) (dvd_pow_self p (by omega : i+1 ≠ 0))) (dvd_pow_self q (by omega : j+1 ≠ 0))) (dvd_pow_self w (by omega : l+1 ≠ 0)))
  have le := Nat.le_of_dvd np dv
  have ul₁ : 19 ≤ u := by
    have dv₁ : 495*u ∣ 495*u*t*s*r*p*q*w := by
      rw [mul_assoc (495*u), mul_assoc (495*u), mul_assoc (495*u), mul_assoc (495*u), mul_assoc (495*u)]
      exact dvd_mul_right ..
    have lb : 495*u*2 ≤ 495*u*t*s*r*p*q*w := by
      simpa only [mul_one] using (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (495*u)) (by omega : 2 ≤ t)) (by omega : 1 ≤ s)) (by omega : 1 ≤ r)) (by omega : 1 ≤ p)) (by omega : 1 ≤ q)) (by omega : 1 ≤ w))
    exact lower hu ul hd (dv₁.trans dv) (lt_of_lt_of_le (by omega) (lb.trans le))
  have ho : d = 0 ∨ e = 0 := by
    by_contra! both
    have cc : 27225 ∣ core d e := by
      exact mul_dvd_mul (mul_dvd_mul (dvd_refl (3^2)) (pow_dvd_pow 5 (by omega : 2 ≤ d+1)))
        (pow_dvd_pow 11 (by omega : 2 ≤ e+1))
    exact repeated hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw np hd
      (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul cc (dvd_pow_self u (by omega : a+1 ≠ 0))) (dvd_pow_self t (by omega : b+1 ≠ 0))) (dvd_pow_self s (by omega : c+1 ≠ 0))) (dvd_pow_self r (by omega : h+1 ≠ 0))) (dvd_pow_self p (by omega : i+1 ≠ 0))) (dvd_pow_self q (by omega : j+1 ≠ 0))) (dvd_pow_self w (by omega : l+1 ≠ 0))) hs
  have cu := (core_coprime d e hu (by omega))
  have ct := (coprime_step hu ht (by omega) (core_coprime d e ht (by omega)) (a+1))
  have cs := (coprime_step ht hs₀ (by omega) (coprime_step hu hs₀ (by omega) (core_coprime d e hs₀ (by omega)) (a+1)) (b+1))
  have cr := (coprime_step hs₀ hr (by omega) (coprime_step ht hr (by omega) (coprime_step hu hr (by omega) (core_coprime d e hr (by omega)) (a+1)) (b+1)) (c+1))
  have cp := (coprime_step hr hp (by omega) (coprime_step hs₀ hp (by omega) (coprime_step ht hp (by omega) (coprime_step hu hp (by omega) (core_coprime d e hp (by omega)) (a+1)) (b+1)) (c+1)) (h+1))
  have cq := (coprime_step hp hq (by omega) (coprime_step hr hq (by omega) (coprime_step hs₀ hq (by omega) (coprime_step ht hq (by omega) (coprime_step hu hq (by omega) (core_coprime d e hq (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1))
  have cw := (coprime_step hq hw₀ (by omega) (coprime_step hp hw₀ (by omega) (coprime_step hr hw₀ (by omega) (coprime_step hs₀ hw₀ (by omega) (coprime_step ht hw₀ (by omega) (coprime_step hu hw₀ (by omega) (core_coprime d e hw₀ (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1))
  have fact : ∑ x ∈ n.divisors, x =
      (∑ x ∈ (core d e).divisors, x)*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) := by
    unfold n
    rw [(cw.pow_right (l+1)).sum_divisors_mul,
        (cq.pow_right (j+1)).sum_divisors_mul,
        (cp.pow_right (i+1)).sum_divisors_mul,
        (cr.pow_right (h+1)).sum_divisors_mul,
        (cs.pow_right (c+1)).sum_divisors_mul,
        (ct.pow_right (b+1)).sum_divisors_mul,
        (cu.pow_right (a+1)).sum_divisors_mul,
        geom_eq hu, geom_eq ht, geom_eq hs₀, geom_eq hr, geom_eq hp, geom_eq hq, geom_eq hw₀]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have div3 : 3 ∣ z+1 := by
    have sum3 : 3 ∣ ∑ x ∈ n.divisors, x := by
      rw [fact]
      exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (core_sigma ho) _) _) _) _) _) _) _)
    have n3 : 3 ∣ n := by
      apply dvd_trans _ dv
      simp only [mul_assoc]
      exact dvd_mul_of_dvd_left (by decide : 3 ∣ 495) _
    omega
  have ab : 2*n < ∑ x ∈ n.divisors, x := by omega
  rw [fact] at ab
  have cov := scale hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw ho ul₁ (le.trans_lt hs) ab
  have bound : z+1 ≤ 330*(5^d*11^e)*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) := by
    have u0 := hu.pos
    have t0 := ht.pos
    have s0 := hs₀.pos
    have r0 := hr.pos
    have p0 := hp.pos
    have q0 := hq.pos
    have pos : 0 < core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1) := by unfold core; positivity
    have ub := upper pos hw₀ cw hd excess
    rw [core_eq] at ub
    refine ub.trans ?_
    calc
      _ = (2*495)*((5^d*11^e)*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^l) := by ring
      _ ≤ (330*w)*((5^d*11^e)*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^l) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  obtain ⟨T,hT,eT⟩ := cov (z+1) bound (by omega) (by omega) (by omega)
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

end OMA.OddWeird511

open OMA.OddWeird511

theorem OMA.solution: OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  change closes [(3,2,true),(5,1,false),(11,1,false)] 13 7
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨u,a⟩,ys,rfl,len₄⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨t,b⟩,ys,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨s,c⟩,ys,rfl,len₂⟩ := List.length_eq_succ_iff.mp len₃
  obtain ⟨⟨r,h⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp len₂
  obtain ⟨⟨p,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨q,j⟩,⟨w,l⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨ul, _, hu, _, ha, ut, _, ht, _, hb, ts, _, hs₀, _, hc, sr, _, hr, _, hh,
      rp, _, hp, _, hi, pq, _, hq, _, hj, qw, _, hw₀, _, hl, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨d,_,rfl,hx₂⟩ := free_slot hx₁
  obtain ⟨e,_,rfl,hx₃⟩ := free_slot hx₂
  obtain rfl := List.forall₂_nil_left_iff.mp hx₃
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw (d:=d) (e:=e)
    (a:=a) (b:=b) (c:=c) (h:=h) (i:=i) (j:=j) (l:=l) hs hw hd
