import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Tactic

/- The two hypotheses leave an exponent of at least four on 3 and a
seventh prime p between 83 and 149. Write n = m y with m containing
all powers of the first seven primes. By deficiency after removing the
largest prime, the excess z = σ(n) - 2n is at most half of n.

Start with the proper divisors of 3^4·7·19·23·31·59. They cover half
of that product except for six small gaps. The same coverage lifts
through every additional prime factor by reserving a residue class
representative whose divisors avoid that prime. For each gap use
σ(m) ∣ 2 m y + z, reducing modulo σ(m) after multiplying by a Bézout
coefficient. A finite scan excludes every remaining y by testing the
possible smallest of the last three primes. -/

namespace OMA.North3159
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

private def reject (p y : ℕ) := (∃ a ∈ Ico 2 (p+2), a ∣ y) ∨
  ∀ a ∈ Ico (p+2) 3000, a^3 ≤ y → ¬a ∣ y
private instance (p y : ℕ) : Decidable (reject p y) := by unfold reject; infer_instance

private def obstruct (m s p z : ℕ) : Prop :=
  ¬Nat.gcd (2*m) s ∣ z ∨
  let c := (Nat.gcdA (2*m) s % (s : ℤ)).toNat
  let a := (c*(2*m))%s
  let b := (c*z)%s
  0 < a ∧ 0 < b ∧ ∀ j ∈ Icc 1 ((a*(10^21/m)+b)/s), reject p ((s*j-b)/a)
private instance (m s p z : ℕ) : Decidable (obstruct m s p z) := by
  unfold obstruct; dsimp only; infer_instance

private def blocked (m s p : ℕ) := ∀ z ∈ ({2,5,6,14,15,18} : Finset ℕ), obstruct m s p z
private instance (m s p : ℕ) : Decidable (blocked m s p) := by unfold blocked; infer_instance

private def scan (p : ℕ) : ℕ → ℕ → List ℕ → Bool
  | m,s,[] => decide (blocked m s p)
  | m,s,r::rs =>
    (List.range 10).all (fun a => decide (10^21 ≤ m*r^(a+1)*rs.prod*(p+2)^3) ||
      scan p (m*r^(a+1)) (s*geom r (a+1)) rs) && decide (10^21 ≤ m*r^11*rs.prod*(p+2)^3)

private def test (p : ℕ) :=
  (List.range 10).all fun a =>
    let m := 3^(a+4)*7*19*23*31*59*p
    decide (10^21 ≤ m*(p+2)^3) ||
    scan p (3^(a+4)*7) (geom 3 (a+4)*8) [19,23,31,59,p]

set_option maxRecDepth 4096 in
private theorem checked : ∀ p ∈ Ico 83 151, Nat.Prime p → test p = true := by decide +kernel

private theorem obstruction {m s p y z r : ℕ} (ob : obstruct m s p z)
    (hm : 0 < m) (hs : 0 < s) (lt : m*y < 10^21) (dv : s ∣ 2*(m*y)+z)
    (rl : p+2 ≤ r) (ru : r < 3000) (low : r^3 ≤ y) (fac : r ∣ y)
    (minp : ∀ a ∈ Ico 2 (p+2), ¬a ∣ y) : False := by
  rcases ob with bad | rest
  · apply bad
    have aux := (Nat.gcd_dvd_right (2*m) s).trans dv
    rw [← mul_assoc 2] at aux
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*m) s) y)).mpr aux
  let c := (Nat.gcdA (2*m) s % (s : ℤ)).toNat
  let a := (c*(2*m))%s
  let b := (c*z)%s
  obtain ⟨ap,bp,all⟩ : 0 < a ∧ 0 < b ∧ ∀ j ∈ Icc 1 ((a*(10^21/m)+b)/s),
      reject p ((s*j-b)/a) := rest
  have hm' : s ∣ a*y+b := by
    have h := dvd_mul_of_dvd_right dv c
    rw [Nat.dvd_iff_mod_eq_zero,mul_add,← mul_assoc 2,← mul_assoc c, Nat.add_mod,
      Nat.mul_mod (c*(2*m)), Nat.mul_mod_mod, Nat.mod_add_mod] at h
    rw [Nat.dvd_iff_mod_eq_zero]
    exact h
  obtain ⟨j,ej⟩ := hm'
  have xu : y ≤ 10^21/m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact lt.le)
  have jl : 1 ≤ j := by by_contra! hj; rw [show j=0 by omega,mul_zero] at ej; omega
  have ju : j ≤ (a*(10^21/m)+b)/s := (Nat.le_div_iff_mul_le hs).mpr (by
    rw [mul_comm,← ej]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ xu) _)
  have h := all j (mem_Icc.mpr ⟨jl,ju⟩)
  rw [← ej, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ap] at h
  rcases h with ⟨w,hw,d⟩|hf
  · exact minp w hw d
  · exact hf r (mem_Ico.mpr ⟨rl,ru⟩) low fac

private theorem scan_step {p m s r : ℕ} {rs : List ℕ} (hr : 0 < r) (e : ℕ)
    (ok : scan p m s (r::rs) = true) (lt : m*r^(e+1)*rs.prod*(p+2)^3 < 10^21) :
    scan p (m*r^(e+1)) (s*geom r (e+1)) rs = true := by
  simp only [scan,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  have small : e < 10 := by
    by_contra! h
    exact lt.not_ge (ok.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hr (by omega))))))
  exact (ok.1 e (List.mem_range.mpr small)).resolve_left lt.not_ge

private def M (d i j k l p e : ℕ) :=
  3^(d+4)*7*19^(i+1)*23^(j+1)*31^(k+1)*59^(l+1)*p^(e+1)
private def G (d i j k l p e : ℕ) :=
  geom 3 (d+4)*8*geom 19 (i+1)*geom 23 (j+1)*geom 31 (k+1)*geom 59 (l+1)*geom p (e+1)

private theorem core_div {d i j k l p e : ℕ} : 453187791*p ∣ M d i j k l p e := by
  change 3^4*7*19*23*31*59*p ∣ M d i j k l p e
  unfold M
  rw [pow_add 3 d, pow_succ 19, pow_succ 23, pow_succ 31, pow_succ 59, pow_succ p]
  exact ⟨3^d*19^i*23^j*31^k*59^l*p^e, by ring⟩

private theorem run_scan {d i j k l p e : ℕ} (hp : p.Prime) (lp : 83 ≤ p) (up : p < 151)
    (bound : M d i j k l p e * (p+2)^3 < 10^21) :
    blocked (M d i j k l p e) (G d i j k l p e) p := by
  have pp := hp.pos
  have dec : ∀ (w r a b : ℕ), 0 < r → w*r^(a+1)*b*(p+2)^3 < 10^21 →
      w*(r*b)*(p+2)^3 < 10^21 := by
    intro w r a b hr h
    rw [← mul_assoc]
    apply lt_of_le_of_lt _ h
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    simpa using Nat.pow_le_pow_right hr (by omega : 1 ≤ a+1)
  unfold M at bound
  let v := 3^(d+4)*7
  have b5 : v*19^(i+1)*23^(j+1)*31^(k+1)*59^(l+1)*p^(e+1)*1*(p+2)^3 < 10^21 := by
    rw [mul_one]; exact bound
  have b4 := dec _ _ _ _ pp b5
  have b3 := dec _ _ _ _ (by decide : 0 < 59) b4
  have b2 := dec _ _ _ _ (by decide : 0 < 31) b3
  have b1 := dec _ _ _ _ (by decide : 0 < 23) b2
  have b0 := dec _ _ _ _ (by decide : 0 < 19) b1
  have root : 3^(d+4)*7*19*23*31*59*p*(p+2)^3 < 10^21 := by
    simp only [v, mul_one, ← mul_assoc] at b0
    exact b0
  have small : d < 10 := by
    by_contra! h
    have a : 3^(10+4)*7*19*23*31*59 ≤ 3^(d+4)*7*19*23*31*59 := by
      repeat' apply Nat.mul_le_mul_right
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact root.not_ge ((by decide : 10^21 ≤ 3^(10+4)*7*19*23*31*59*83*85^3).trans
      (Nat.mul_le_mul (Nat.mul_le_mul a lp) (Nat.pow_le_pow_left (by omega) _)))
  have start := checked p (mem_Ico.mpr ⟨lp,up⟩) hp
  simp only [test,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at start
  have a0 := (start d (List.mem_range.mpr small)).resolve_left root.not_ge
  have a1 := scan_step (by decide) i a0 b1
  have a2 := scan_step (by decide) j a1 b2
  have a3 := scan_step (by decide) k a2 b3
  have a4 := scan_step (by decide) l a3 b4
  have a5 := scan_step pp e a4 b5
  exact of_decide_eq_true a5

-- A bounded subset-sum certificate, extended by large individual divisors.
private def allowed (z : ℕ) := z ≠ 2 ∧ z ≠ 5 ∧ z ≠ 6 ∧ z ≠ 14 ∧ z ≠ 15 ∧ z ≠ 18
private instance (z : ℕ) : Decidable (allowed z) := by unfold allowed; infer_instance

private theorem large {z : ℕ} (h : 18 < z) : allowed z := by unfold allowed; omega

private def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → allowed z → ∃ T ⊆ A, ∑ x ∈ T, x = z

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

private def grow (m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+18 ≤ n) && grow m t (n+d) d L

private theorem enlarge {n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : Covers S n) (h : grow m t n last L = true) : Covers m.properDivisors t := by
  induction L generalizing n last S with
  | nil =>
    simp only [grow,decide_eq_true_eq] at h
    intro z hz ok
    obtain ⟨T,ht,e⟩ := cov z (hz.trans h) ok
    exact ⟨T,ht.trans sub,e⟩
  | cons a L ih =>
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨la,dv,lt,gap⟩,h⟩ := h
    have add : insert a S ⊆ m.properDivisors := insert_subset (Nat.mem_properDivisors.mpr ⟨dv,lt⟩) sub
    refine ih add ?_ ?_ h
    · intro x hx
      rcases mem_insert.mp hx with rfl|hm
      · exact le_rfl
      · exact (ub x hm).trans la.le
    · intro z hz ok
      by_cases hz₀ : z ≤ n
      · obtain ⟨T,ht,e⟩ := cov z hz₀ ok
        exact ⟨T,ht.trans (subset_insert ..),e⟩
      obtain ⟨T,ht,e⟩ := cov (z-a) (by omega) (large (by omega))
      refine ⟨insert a T,insert_subset_insert _ ht,?_⟩
      rw [sum_insert (fun hh => (not_le.mpr la) (ub _ (ht hh))),e]; omega

private def Scaled (m : ℕ) := ∃ n : ℕ, m ≤ 2*n ∧ Covers m.properDivisors n

private theorem start {m k n last : ℕ} {L D : List ℕ} (nd : L.Nodup)
    (h : ∀ d ∈ L, d ∣ m ∧ d < m ∧ d ≤ last)
    (ok : ∀ z ∈ range (k+1), allowed z → possible L z = true)
    (cert : grow m n k last D = true) (le : m ≤ 2*n) : Scaled m := by
  have init : Covers L.toFinset k := fun z hz s => possible_sound nd (ok z (mem_range.mpr (by omega)) s)
  refine ⟨n,le,enlarge ?_ ?_ init cert⟩
  · intro d hd
    obtain ⟨a,b,_⟩ := h _ (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨a,b⟩
  · exact fun d hd => (h d (List.mem_toFinset.mp hd)).2.2

private def Base (m : ℕ) := m=453187791

private theorem seed {m : ℕ} (h : m=453187791) : Scaled m := by
  subst m
  · exact start (k:=91) (n:=226593896) (last:=27) (L:=[1, 3, 7, 9, 19, 21, 23, 27])
      (D:=[69, 133, 217, 483, 837, 1767, 3363, 6417, 13041, 25783, 49383, 94829, 180481, 365769, 729771, 1135809, 2560383, 4872987, 7950663, 16784733, 23851989, 50354199, 64741113, 151062597]) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

-- For primes in a seed, reserve the divisors avoiding this prime.
private def bank (p : ℕ) : List ℕ :=
  let L : List ℕ := [1, 3, 7, 9, 19, 21, 23, 27, 31, 57, 59, 63, 69, 81]
  L.filter (fun d => decide (¬p ∣ d))

private def bankOK (m : ℕ) := ∀ p ∈ range 60, Nat.Prime p → p ∣ m →
  (bank p).Nodup ∧ (∀ d ∈ bank p, d ∣ m ∧ d < m ∧ ¬p ∣ d) ∧
  ∀ r ∈ range p, ∃ j ∈ range 5, possible (bank p) (r+j*p) = true

private instance (m : ℕ) : Decidable (bankOK m) := by unfold bankOK; infer_instance

private theorem bank_ok {m : ℕ} (hm : Base m) : bankOK m := by
  rcases hm with rfl
  decide +kernel

private theorem small {m p : ℕ} (hm : Base m) (hp : p.Prime) (d : p ∣ m) : p ≤ 59 := by
  have h : p ∣ 3^4*7*19*23*31*59 := d.trans (by rcases hm with rfl; decide)
  simp only [hp.dvd_mul] at h
  rcases h with (((((a|a)|a)|a)|a)|a)
  · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow a); omega
  all_goals have := Nat.le_of_dvd (by decide) a; omega

private theorem base_lb {m : ℕ} (hm : Base m) : 453187791 ≤ m := by unfold Base at hm; omega

private theorem reserve {m p r : ℕ} (hm : Base m) (hp : p.Prime) (ub : p ≤ 4000000) (hr : r < p) :
    ∃ j : ℕ, j ≤ 19 ∧ ∃ T ⊆ m.properDivisors, (∀ d ∈ T, ¬ p ∣ d) ∧ ∑ d ∈ T, d = r+j*p := by
  by_cases h : p ∣ m
  · obtain ⟨nd,facts,sh⟩ := bank_ok hm p (mem_range.mpr (Nat.lt_succ_of_le (small hm hp h))) hp h
    obtain ⟨v,hv,c⟩ := sh r (mem_range.mpr hr)
    obtain ⟨T,hT,eT⟩ := possible_sound nd c
    refine ⟨v,by have := mem_range.mp hv; omega,T,?_,?_,eT⟩
    · intro d hd
      obtain ⟨a,b,_⟩ := facts d (List.mem_toFinset.mp (hT hd))
      exact Nat.mem_properDivisors.mpr ⟨a,b⟩
    · exact fun d hd => (facts d (List.mem_toFinset.mp (hT hd))).2.2
  · obtain ⟨n,le,c⟩ := seed hm
    have := base_lb hm
    obtain ⟨T,hT,eT⟩ := c (r+19*p) (by omega) (by unfold allowed; omega)
    exact ⟨19,le_rfl,T,hT,fun d hd dv => h (dv.trans (Nat.mem_properDivisors.mp (hT hd)).1),eT⟩

private theorem lift {A m p : ℕ} (hm : Base m) (dv : m ∣ A) (np : 0 < A)
    (sc : Scaled A) (hp : p.Prime) (ub : p ≤ 4000000) : Scaled (A*p) := by
  obtain ⟨n,le,hc⟩ := sc
  have pp := hp.pos
  refine ⟨n*p,by rw [← mul_assoc 2]; exact Nat.mul_le_mul_right _ le,?_⟩
  intro z hi ok
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  obtain ⟨v,vb,T,hT,rsv,eT⟩ := reserve hm hp ub (Nat.mod_lt z pp)
  have lb := (base_lb hm).trans (Nat.le_of_dvd np dv)
  have yl : 38 ≤ z/p := (Nat.le_div_iff_mul_le pp).mpr (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) (by unfold y allowed; omega)
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact rsv _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hT hd)
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem all_lifts {b m : ℕ} (hm : Base m) (dv : m ∣ b) (bp : 0 < b)
    (ub : ∀ p : ℕ, p.Prime → p ∣ b → p ≤ 4000000) : Scaled b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    obtain ⟨k,rfl⟩ := dv
    by_cases h : k=1
    · simpa [h] using seed hm
    obtain ⟨p,hp,r,hr⟩ := Nat.exists_prime_and_dvd h
    have pe := ub p hp (dvd_mul_of_dvd_right (show p ∣ k from ⟨r,hr⟩) m)
    rw [hr,mul_comm p r,← mul_assoc] at bp ub ih ⊢
    have rp : 0 < m*r := Nat.pos_of_mul_pos_right bp
    have ml := lt_mul_of_one_lt_right rp hp.one_lt
    exact lift hm (dvd_mul_right ..) rp (ih _ ml (dvd_mul_right ..) rp
      fun t ht td => ub t ht (dvd_mul_of_dvd_left td p)) hp pe

private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem not_weird {d i j k l p e r a q b w c : ℕ}
    (hp : p.Prime) (lp : 83 ≤ p) (up : p < 151)
    (hr : r.Prime) (pr : p+2 ≤ r) (hq : q.Prime) (rq : r+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hs : M d i j k l p e*r^(a+1)*q^(b+1)*w^(c+1) < 10^21) (hw : Nat.Weird (M d i j k l p e*r^(a+1)*q^(b+1)*w^(c+1)))
    (hd : ∀ x ∈ (M d i j k l p e*r^(a+1)*q^(b+1)*w^(c+1)).properDivisors, x.Deficient) : False := by
  let n := M d i j k l p e*r^(a+1)*q^(b+1)*w^(c+1)
  let y := r^(a+1)*q^(b+1)*w^(c+1)
  have en : n = M d i j k l p e*y := by simp only [n,y,← mul_assoc]
  have pp := hp.pos
  have rp := hr.pos
  have qp := hq.pos
  have wp := hw₀.pos
  have mp : 0 < M d i j k l p e := by unfold M; positivity
  have ry := mul_dvd_mul (mul_dvd_mul (dvd_pow_self r (Nat.succ_ne_zero a))
    (dvd_pow_self q (Nat.succ_ne_zero b))) (dvd_pow_self w (Nat.succ_ne_zero c))
  have le := Nat.le_of_dvd (show 0 < y by unfold y; positivity) ry
  have ml := Nat.le_of_dvd mp (core_div (d:=d) (i:=i) (j:=j) (k:=k) (l:=l) (e:=e) (p:=p))
  have lt : M d i j k l p e*y < 10^21 := en ▸ (show n < 10^21 from hs)
  have prod := (Nat.mul_le_mul ml le).trans_lt lt
  have ru : r < 3000 := by
    by_contra! h
    exact prod.not_ge ((by decide : 10^21 ≤ 453187791*83*(3000*3000*3000)).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ lp)
        (Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega))))
  have wu : w ≤ 4000000 := by
    by_contra! h
    exact prod.not_ge ((by decide : 10^21 ≤ 453187791*83*(85*87*4000000)).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ lp)
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h.le)))
  have cover : Scaled n := by
    apply all_lifts (b:=n) (m:=453187791) rfl _ hw.pos
    · intro t ht td
      unfold n M at td
      simp only [ht.dvd_mul] at td
      rcases td with (((((((((f|f)|f)|f)|f)|f)|f)|f)|f)|f)
      all_goals first | replace f := ht.dvd_of_dvd_pow f | skip
      all_goals have := Nat.le_of_dvd (by positivity) f; omega
    · rw [en]
      exact dvd_mul_of_dvd_left ((dvd_mul_right 453187791 p).trans core_div) _
  have lb : r^3 ≤ y := by
    rw [pow_succ,sq]; exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)).trans le
  have bl := run_scan hp lp up ((Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left pr 3).trans lb)).trans_lt lt)
  have minp : ∀ t ∈ Ico 2 (p+2), ¬ t ∣ y := by
    intro t ht dv
    obtain ⟨tl,tu⟩ := mem_Ico.mp ht
    obtain ⟨u,hu,ud⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
    have ul := Nat.le_of_dvd (by omega) ud
    have d := ud.trans dv
    unfold y at d
    simp only [hu.dvd_mul] at d
    rcases d with ((d|d)|d)
    · have := (Nat.prime_dvd_prime_iff_eq hu hr).mp (hu.dvd_of_dvd_pow d); omega
    · have := (Nat.prime_dvd_prime_iff_eq hu hq).mp (hu.dvd_of_dvd_pow d); omega
    · have := (Nat.prime_dvd_prime_iff_eq hu hw₀).mp (hu.dvd_of_dvd_pow d); omega
  have c3 : Nat.Prime 3 := by decide
  have c7 : Nat.Prime 7 := by decide
  have c19 : Nat.Prime 19 := by decide
  have c23 : Nat.Prime 23 := by decide
  have c31 : Nat.Prime 31 := by decide
  have c59 : Nat.Prime 59 := by decide
  have a7 : ∀ {x : ℕ}, x.Prime → 3 < x → (3^(d+4)).Coprime x := by
    intro x hx lx
    exact Nat.Coprime.pow_left _ (c3.coprime_iff_not_dvd.mpr
      fun h => lx.ne ((Nat.prime_dvd_prime_iff_eq c3 hx).mp h))
  have a19 : ∀ {x : ℕ}, x.Prime → 7 < x → (3^(d+4)*7).Coprime x := by
    intro x hx lx
    simpa only [pow_one] using coprime_step c7 hx lx (a7 hx (by omega)) 1
  have a23 {x : ℕ} (h : x.Prime) (l : 19 < x) := coprime_step c19 h l (a19 h (by omega)) (i+1)
  have a31 {x : ℕ} (h : x.Prime) (l : 23 < x) := coprime_step c23 h l (a23 h (by omega)) (j+1)
  have a59 {x : ℕ} (h : x.Prime) (l : 31 < x) := coprime_step c31 h l (a31 h (by omega)) (k+1)
  have ap {x : ℕ} (h : x.Prime) (g : 59 < x) := coprime_step c59 h g (a59 h (by omega)) (l+1)
  have ar {x : ℕ} (h : x.Prime) (g : p < x) := coprime_step hp h g (ap h (by omega)) (e+1)
  have aq {x : ℕ} (h : x.Prime) (g : r < x) := coprime_step hr h g (ar h (by omega)) (a+1)
  have cw := coprime_step hq hw₀ (by omega) (aq hw₀ (by omega)) (b+1)
  have fact : ∑ x ∈ n.divisors, x =
      G d i j k l p e * geom r (a+1)*geom q (b+1)*geom w (c+1) := by
    unfold n M G
    rw [(cw.pow_right (c+1)).sum_divisors_mul,
        ((aq hq (by omega)).pow_right (b+1)).sum_divisors_mul,
        ((ar hr (by omega)).pow_right (a+1)).sum_divisors_mul,
        ((ap hp (by omega)).pow_right (e+1)).sum_divisors_mul,
        ((a59 c59 (by decide)).pow_right (l+1)).sum_divisors_mul,
        ((a31 c31 (by decide)).pow_right (k+1)).sum_divisors_mul,
        ((a23 c23 (by decide)).pow_right (j+1)).sum_divisors_mul,
        ((a19 c19 (by decide)).pow_right (i+1)).sum_divisors_mul,
        (a7 c7 (by decide)).sum_divisors_mul,
        geom_eq c3, geom_eq c19, geom_eq c23, geom_eq c31, geom_eq c59,
        geom_eq hp, geom_eq hr, geom_eq hq, geom_eq hw₀]
    rw [show ∑ x ∈ Nat.divisors 7, x = 8 by decide]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have good : allowed (z+1) := by
    by_contra h
    have gaps : z+1 ∈ ({2,5,6,14,15,18} : Finset ℕ) := by
      simp only [mem_insert,mem_singleton]; unfold allowed at h; omega
    have gp : 0 < G d i j k l p e := by
      by_contra! non
      rw [show G d i j k l p e = 0 by omega,zero_mul,zero_mul,zero_mul] at fact
      omega
    refine obstruction (bl _ gaps) mp gp lt ?_ pr ru lb
      ((dvd_mul_right r q).trans ((dvd_mul_right (r*q) w).trans ry)) minp
    rw [← en,← excess,fact,mul_assoc,mul_assoc]
    exact dvd_mul_right ..
  obtain ⟨t,bt,hc⟩ := cover
  have bound : z+1 ≤ t := by
    let u := M d i j k l p e*r^(a+1)*q^(b+1)
    have pos : 0 < u := by unfold u; positivity
    have ub := upper pos hw₀ cw hd excess
    have lt : 4*(u*w^c) ≤ n := by
      change _ ≤ u*w^(c+1)
      rw [pow_succ,mul_comm 4,← mul_assoc u (w^c) w]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [mul_assoc] at ub
    omega
  obtain ⟨T,hT,eT⟩ := hc _ bound good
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


private theorem strip :
    (closes [(3,3,true),(7,1,true),(19,1,false),(23,1,false),(31,1,false),(59,1,false)] 83 4 ∧
     closes [(3,4,false),(7,1,true),(19,1,false),(23,1,false),(31,1,false),(59,1,false)] 151 4) →
    closes [(3,3,false),(7,1,true),(19,1,false),(23,1,false),(31,1,false),(59,1,false)] 81 4 := by
  rintro ⟨h3,h4⟩ xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨p,e⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨r,a⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨q,b⟩,⟨w,c⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨l₀,tp,hp,op,he,tail⟩ := hy
  have lp : 83 ≤ p := by
    by_contra! h
    interval_cases p <;> revert hp <;> decide
  obtain ⟨d,tailx,rfl,hx₀⟩ := free_slot hx
  cases d with
  | zero =>
    refine h3 ((3,3)::tailx) [(p,e),(r,a),(q,b),(w,c)] ⟨.cons ?_ hx₀, ⟨lp,tp,hp,op,he,tail⟩,rfl⟩
    exact ⟨by decide,rfl,le_rfl,fun _ => rfl⟩
  | succ d =>
    rw [show d.succ + 3 = d + 4 by omega]
    by_cases up : 151 ≤ p
    · refine h4 ((3,d+4)::tailx) [(p,e),(r,a),(q,b),(w,c)] ⟨.cons ?_ hx₀,⟨up,tp,hp,op,he,tail⟩,rfl⟩
      exact ⟨show Nat.Prime 3 by decide,rfl,show 4 ≤ d+4 by omega,by simp⟩
    obtain ⟨pr, _, hr, _, ha, rq, _, hq, _, hb, qw, _, hw₀, _, hc, _⟩ := tail
    obtain ⟨_,rfl,hx₁⟩ := fixed_slot hx₀
    obtain ⟨i,_,rfl,hx₂⟩ := free_slot hx₁
    obtain ⟨j,_,rfl,hx₃⟩ := free_slot hx₂
    obtain ⟨k,_,rfl,hx₄⟩ := free_slot hx₃
    obtain ⟨l,_,rfl,hx₅⟩ := free_slot hx₄
    obtain rfl := List.forall₂_nil_left_iff.mp hx₅
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    unfold excludes
    intro _
    dsimp only
    intro hs hw hd
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, pow_one, ← mul_assoc] at hs hw hd
    exact not_weird (d:=d) (i:=i) (j:=j) (k:=k) (l:=l) (e:=e) (a:=a) (b:=b) (c:=c)
      hp lp (by omega) hr pr hq rq hw₀ qw hs hw hd

end OMA.North3159

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  exact OMA.North3159.strip

