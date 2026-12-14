import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib.Tactic

/- Let u be the least free prime. Euler's product bound forces u ≤ 600.
The 315 divisors are insufficient alone: the sum below 315 is 309.
Include 353 and u, certify a seed interval with a bit vector, and add
larger divisors in increasing order. Round quotients down to multiples
of 23 when lifting to the final three prime powers.

The excess must be 6 modulo 12. The seed only misses (u, excess)
= (359,666), (359,1026), (373,1038), (383,1050) in that class.
Divisibility and a size bound leave fourteen candidate products and
divisor sums, incompatible with the first of the last three primes. -/

namespace OMA.OddWeird315At353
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

private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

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

private def allowed (u z : ℕ) := 1062 ≤ z ∨ 23 ∣ z ∨
  z%12 = 6 ∧ (u ≠ 359 ∨ (z ≠ 666 ∧ z ≠ 1026)) ∧ (u ≠ 373 ∨ z ≠ 1038) ∧ (u ≠ 383 ∨ z ≠ 1050)

private def Covers (u : ℕ) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → allowed u z → ∃ T ⊆ A, ∑ x ∈ T, x = z

private def seed (u : ℕ) := [1,3,5,7,9,15,21,35,45,63,105,315,353,1059,1765,u,3*u]

private def initial (u : ℕ) := 2739+4*u

private def core (u a b : ℕ) := 315*353^(a+1)*u^(b+1)

private def target (u a b : ℕ) := 10*353^(a+1)*u^(b+1)

private def interleave : ℕ → List ℕ → List ℕ → List ℕ
  | 0, L, R => L ++ R
  | _+1, [], R => R
  | _+1, L, [] => L
  | k+1, x::xs, y::ys => if x < y then x :: interleave k xs (y::ys)
    else y :: interleave k (x::xs) ys

private def extra (u a b : ℕ) : List ℕ :=
  ((List.range (a+2)).flatMap fun i => (List.range (b+2)).map fun j =>
    if i+j = 0 then [] else
    let ds := if i+j = 1 then (if i = 1 then [7,9,15,21,35,45,63,105,315]
      else [5,7,9,15,21,35,45,63,105,315])
      else if i+j = a+b+2 then [1,3,5,7,9]
      else [1,3,5,7,9,15,21,35,45,63,105,315]
    ds.map (· * (353^i*u^j))).foldr (interleave 128) []

private def grow (m t : ℕ) : ℕ → ℕ → List ℕ → Bool
  | n, _, [] => decide (t ≤ n)
  | n, prev, d :: L => decide (prev < d ∧ d ∣ m ∧ d < m ∧ d+1061 ≤ n) && grow m t (n+d) d L

private def checks (u a b : ℕ) : Prop :=
  grow (core u a b) (target u a b) (initial u) (max 1765 (3*u)) (extra u a b) = true

private instance (u a b : ℕ) : Decidable (checks u a b) := by unfold checks; infer_instance

private def start (u : ℕ) :=
  let L := seed u
  let v := choices L
  let w := initial u - 1061
  L.Nodup ∧ (∀ d ∈ L, d ∣ 315*353*u ∧ d < 315*353*u ∧ d ≤ max 1765 (3*u)) ∧
    (v >>> 1062) % 2^w = 2^w-1 ∧
    (∀ i ∈ range 47, v.testBit (23*i) = true) ∧
    ∀ i ∈ range 89, (u ≠ 359 ∨ (i ≠ 55 ∧ i ≠ 85)) → (u ≠ 373 ∨ i ≠ 86) →
      (u ≠ 383 ∨ i ≠ 87) → v.testBit (i*12+6) = true

private instance (u : ℕ) : Decidable (start u) := by unfold start; dsimp only; infer_instance

private theorem initial_test : ∀ u ∈ Ico 355 601, Nat.Prime u → start u := by decide +kernel

private theorem tests : ∀ u ∈ Ico 355 601, Nat.Prime u → ∀ a ∈ range 3, ∀ b ∈ range 3,
    a+b ≤ 2 → checks u a b := by decide +kernel

private theorem fromMask {v n z u : ℕ} (hm : (v >>> 1062) % 2^(n-1061) = 2^(n-1061)-1)
    (h₁ : ∀ i ∈ range 47, v.testBit (23*i) = true)
    (h₂ : ∀ i ∈ range 89, (u ≠ 359 ∨ (i ≠ 55 ∧ i ≠ 85)) → (u ≠ 373 ∨ i ≠ 86) →
      (u ≠ 383 ∨ i ≠ 87) → v.testBit (i*12+6) = true)
    (hz : z ≤ n) (ok : allowed u z) : v.testBit z = true := by
  by_cases hi : 1062 ≤ z
  · have hi' : z-1062 < n - 1061 := by omega
    have := congrArg (fun x : ℕ => x.testBit (z-1062)) hm
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.add_sub_of_le hi,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi', Bool.true_and] at this
    exact this
  rcases ok with h | ⟨i,rfl⟩ | ⟨eq,h3,h4,h5⟩
  · contradiction
  · exact h₁ i (mem_range.mpr (by omega))
  · rw [show z = z/12*12+6 by omega]
    exact h₂ (z/12) (mem_range.mpr (by omega)) (by omega) (by omega) (by omega)

private theorem initial_ok {u : ℕ} (hu : u.Prime) (ul : 355 ≤ u) (uu : u ≤ 600) :
    Covers u (seed u).toFinset (initial u) := by
  obtain ⟨nd,_,hm,h₁,h₂⟩ := initial_test u (mem_Ico.mpr ⟨ul,by omega⟩) hu
  intro z hz ok
  exact possible_sound nd (fromMask hm h₁ h₂ hz ok)

private theorem enlarge {u n m t last : ℕ} {S : Finset ℕ} {L : List ℕ}
    (sub : S ⊆ m.properDivisors) (ub : ∀ x ∈ S, x ≤ last)
    (cov : Covers u S n) (h : grow m t n last L = true) : Covers u m.properDivisors t := by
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
      obtain ⟨T,ht,e⟩ := cov (z-a) (by omega) (Or.inl (by omega))
      refine ⟨insert a T,insert_subset_insert _ ht,?_⟩
      rw [sum_insert (fun hh => (not_le.mpr la) (ub _ (ht hh))),e]; omega

private theorem base {u a b : ℕ} (hu : u.Prime) (ul : 355 ≤ u) (uu : u ≤ 600)
    (ab : a+b ≤ 2) : Covers u (core u a b).properDivisors (target u a b) := by
  have mem : u ∈ Ico 355 601 := mem_Ico.mpr ⟨ul,by omega⟩
  have st := (initial_test u mem hu).2.1
  have fact : core u a b = 315*353*u * (353^a*u^b) := by unfold core; ring
  have lc : 315*353*u ≤ core u a b := by
    rw [fact]; exact Nat.le_mul_of_pos_right _ (by positivity)
  refine enlarge ?_ ?_ (initial_ok hu ul uu)
    (tests u mem hu a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega)) ab)
  · intro x hx
    obtain ⟨dv,lt,_⟩ := st _ (List.mem_toFinset.mp hx)
    exact Nat.mem_properDivisors.mpr ⟨dv.trans (fact.symm ▸ dvd_mul_right _ (353^a*u^b)),lt.trans_le lc⟩
  · exact fun x hx => (st _ (List.mem_toFinset.mp hx)).2.2

private theorem lift {u A p n : ℕ} (ha : Covers u A.properDivisors n)
    (hp : p.Prime) (hc : A.Coprime p) (gap : 23*p+1061 ≤ n) (i : ℕ) :
    Covers u (A*p^i).properDivisors (n*p^i) := by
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
    let b := (z-1062)/p
    let y := 23*(b/23)
    have yt : y ≤ b ∧ b ≤ y+22 ∧ allowed u y := by
      have br : b%23 + y = b := Nat.mod_add_div b 23
      exact ⟨by omega,by omega,Or.inr (Or.inl (dvd_mul_right ..))⟩
    have bh : b*p ≤ z-1062 := Nat.div_mul_le_self _ _
    have bl : z-1062 < b*p+p := Nat.lt_div_mul_add (a := z-1062) hp.pos
    have yh := (Nat.mul_le_mul_right p yt.1).trans bh
    have yl := Nat.mul_le_mul_right p yt.2.1
    rw [add_mul] at yl
    obtain ⟨T,hT,eT⟩ := ha (z-y*p) (by omega) (Or.inl (by omega))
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

private def coef (u a b : ℕ) := 624*geom 353 (a+1)*geom u (b+1)

private def obstruction (u a b z : ℕ) := Nat.gcd (2*core u a b) (coef u a b) ∣ z

private instance (u a b z : ℕ) : Decidable (obstruction u a b z) := by
  unfold obstruction; infer_instance

private theorem exceptions {u a b x y z : ℕ} (ab : a+b ≤ 2)
    (hz : z%12 = 6) (hs : core u a b*x < 10^21)
    (eq : coef u a b*y = 2*(core u a b*x)+z) (exc : ¬allowed u z) :
    ∃ j < 14, x = 2111657311 + 4860560848*j ∧ y = 2120237921 + 4880311485*j := by
  have dv : obstruction u a b z := by
    let g := Nat.gcd (2*core u a b) (coef u a b)
    have d : g ∣ 2*(core u a b*x)+z := by
      rw [← eq]; exact (Nat.gcd_dvd_right ..).trans (dvd_mul_right ..)
    rw [← mul_assoc] at d
    exact (Nat.dvd_add_right ((Nat.gcd_dvd_left ..).trans (dvd_mul_right ..))).mp d
  have opt : u=359 ∧ z=666 ∨ u=359 ∧ z=1026 ∨ u=373 ∧ z=1038 ∨ u=383 ∧ z=1050 := by
    unfold allowed at exc; omega
  have cut : ∀ i ∈ range 3, ∀ j ∈ range 3, i+j ≤ 2 →
      ¬obstruction 359 i j 666 ∧ ¬obstruction 359 i j 1026 ∧
      (obstruction 373 i j 1038 → i=1 ∧ j=0) ∧ (obstruction 383 i j 1050 → i=1 ∧ j=1) := by
    decide +kernel
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cut a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega)) ab
  rcases opt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · contradiction
  · contradiction
  · obtain ⟨rfl,rfl⟩ := h₃ dv
    change 14640934455*x < 10^21 at hs
    change 29163365088*y = 2*(14640934455*x)+1038 at eq
    have id : x + 2748903537 + 4860560848*(3006202838*x+106) = 4860560848*(2994036725*y) := by
      linarith only [eq]
    have dx : 4860560848 ∣ x+2748903537 :=
      (Nat.dvd_add_left (dvd_mul_right ..)).mp ⟨_,id⟩
    obtain ⟨j,h⟩ := dx
    cases j with
    | zero => linarith only [h]
    | succ j =>
      have hx : x = 2111657311 + 4860560848*j := by linarith only [h]
      exact ⟨j,by linarith only [hx,hs],hx,by linarith only [eq,hx]⟩
  · obtain ⟨rfl,rfl⟩ := h₄ dv
    change 5757812424315*x < 10^21 at hs
    change 11468298378576*y = 2*(5757812424315*x)+1050 at eq
    have id : x + 849342123831 + 1911383063096*(1803504340864*x+164) =
        1911383063096*(1796092368409*y) := by linarith only [eq]
    have dx : 1911383063096 ∣ x+849342123831 :=
      (Nat.dvd_add_left (dvd_mul_right ..)).mp ⟨_,id⟩
    obtain ⟨j,h⟩ := dx
    cases j with
    | zero => linarith only [h]
    | succ j => linarith only [h,hs]

private theorem no_tail {u a b p i x y z : ℕ} (ab : a+b ≤ 2) (pl : 355 ≤ p)
    (px : p^(i+1) ∣ x) (py : geom p (i+1) ∣ y) (cub : p^3 ≤ x)
    (hz : z%12 = 6) (hs : core u a b*x < 10^21)
    (eq : coef u a b*y = 2*(core u a b*x)+z) : allowed u z := by
  by_contra bad
  obtain ⟨j,jl,hx,hy⟩ := exceptions ab hz hs eq bad
  have pu : p < 4100 := by
    by_contra! h
    have := (Nat.pow_le_pow_left h 3).trans cub
    omega
  have cut : ∀ t ∈ range 14, ∀ v ∈ Ico 355 4100, v ∣ 2111657311 + 4860560848*t →
      ¬ v^2 ∣ 2111657311 + 4860560848*t ∧ ¬ (1+v) ∣ 2120237921 + 4880311485*t := by
    decide +kernel
  obtain ⟨h₂,h₁⟩ := cut j (mem_range.mpr jl) p (mem_Ico.mpr ⟨pl,pu⟩)
    (hx ▸ (dvd_pow_self p (Nat.succ_ne_zero i)).trans px)
  cases i with
  | zero =>
    rw [← hy] at h₁
    exact h₁ (by simpa only [geom,Nat.zero_add,pow_one] using py)
  | succ i =>
    rw [← hx] at h₂
    exact h₂ ((pow_dvd_pow _ (by omega : 2 ≤ i+1+1)).trans px)

private theorem prime353 : Nat.Prime 353 := by decide +kernel

private theorem core_cp (a b : ℕ) {u p : ℕ} (hu : u.Prime) (hp : p.Prime) (ul : 355 ≤ u)
    (up : u+2 ≤ p) : (core u a b).Coprime p := by
  exact coprime_step hu hp (by omega)
    (coprime_step prime353 hp (by omega) (hp.coprime_iff_not_dvd.mpr
      (fun h => (by omega : ¬p ≤ 315) (Nat.le_of_dvd (by decide) h))).symm (a+1)) (b+1)

private theorem core_sum (a b : ℕ) {u : ℕ} (hu : u.Prime) (ul : 355 ≤ u) :
    (∑ d ∈ (core u a b).divisors, d) = coef u a b := by
  have cu : Nat.Coprime 315 u := (hu.coprime_iff_not_dvd.mpr
    (fun h => (by omega : ¬u ≤ 315) (Nat.le_of_dvd (by decide) h))).symm
  unfold core coef
  rw [((coprime_step prime353 hu (by omega) cu (a+1)).pow_right (b+1)).sum_divisors_mul,
    ((by decide : Nat.Coprime 315 353).pow_right (a+1)).sum_divisors_mul,
    geom_eq prime353,geom_eq hu,show (∑ d ∈ (315:ℕ).divisors, d) = 624 by decide +kernel]

private theorem mul_bound {x n d m y a b c : ℕ} (h : x*d ≤ n*m) (r : y*b ≤ a*c) :
    x*y*(d*b) ≤ n*a*(m*c) := by
  rw [mul_mul_mul_comm x, mul_mul_mul_comm n]
  exact Nat.mul_le_mul h r


private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

private theorem geomb {p k : ℕ} (hk : k+1 ≤ p) (i : ℕ) : geom p i * k ≤ p^i*(k+1) := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom,add_mul,pow_succ]
    calc
      _ ≤ p^i*p + p^i*p*k := Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ hk)) le_rfl
      _ = _ := by ring

private theorem clip {u p q w a b i j l : ℕ}
    (up : u+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (ab : 2*(core u a b*p^(i+1)*q^(j+1)*w^(l+1)) <
      coef u a b*geom p (i+1)*geom q (j+1)*geom w (l+1)) : u ≤ 600 := by
  by_contra! gu
  unfold core coef at ab
  have le := mul_bound (mul_bound (mul_bound (mul_bound
    (mul_bound (show 624*315 ≤ 315*624 from by decide)
    (geomb (p:=353) (k:=352) (by decide) (a+1)))
    (geomb (p:=u) (k:=600) (by omega) (b+1)))
    (geomb (p:=p) (k:=600) (by omega) (i+1)))
    (geomb (p:=q) (k:=600) (by omega) (j+1)))
    (geomb (p:=w) (k:=600) (by omega) (l+1))
  have h := Nat.mul_lt_mul_of_pos_right ab (by decide : 0 < 315*352*600*600*600*600)
  omega

private theorem limits {u p q w a b i j l : ℕ}
    (hu : u.Prime) (ul : 355 ≤ u) (hp : p.Prime) (up : u+2 ≤ p)
    (hq : q.Prime) (pq : p+2 ≤ q) (hw : w.Prime) (qw : q+2 ≤ w)
    (hs : core u a b*p^(i+1)*q^(j+1)*w^(l+1) < 10^21) :
    a+b ≤ 2 ∧ p ≤ 30000 ∧ q ≤ 270000 ∧ w ≤ 210000000 := by
  have lu := first_power (i:=b) hu
  have lp := first_power (i:=i) hp
  have lq := first_power (i:=j) hq
  have lw := first_power (i:=l) hw
  have lc : 315*353*355 ≤ core u a b :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (first_power (i:=a) prime353)) (ul.trans lu)
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have fact : core u a b = 315*353*u*(353^a*u^b) := by unfold core; ring
    have lhs : 353^3 ≤ 353^a*u^b := by
      exact (Nat.pow_le_pow_right (by decide : 0<353) (by omega : 3 ≤ a+b)).trans
        (by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 353 ≤ u) b))
    have lc' : 315*353*355*353^3 ≤ core u a b := by
      rw [fact]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ul) lhs
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lc' ((by omega : 355 ≤ p).trans lp))
      ((by omega : 355 ≤ q).trans lq)) ((by omega : 355 ≤ w).trans lw)).trans_lt hs
    exact (by decide : ¬315*353*355*353^3*355*355*355 < 10^21) this
  · by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lc ((by omega : 30000 ≤ p).trans lp))
      ((by omega : 30000 ≤ q).trans lq)) ((by omega : 30000 ≤ w).trans lw)).trans_lt hs
    exact (by decide : ¬315*353*355*30000*30000*30000 < 10^21) this
  · by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lc ((by omega : 355 ≤ p).trans lp))
      ((by omega : 270000 ≤ q).trans lq)) ((by omega : 270000 ≤ w).trans lw)).trans_lt hs
    exact (by decide : ¬315*353*355*355*270000*270000 < 10^21) this
  · by_contra! h
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lc ((by omega : 355 ≤ p).trans lp))
      ((by omega : 355 ≤ q).trans lq)) ((by omega : 210000000 ≤ w).trans lw)).trans_lt hs
    exact (by decide : ¬315*353*355*355*355*210000000 < 10^21) this

private theorem scale {u p q w a b i j l : ℕ}
    (hu : u.Prime) (ul : 355 ≤ u) (uu : u ≤ 600)
    (hp : p.Prime) (up : u+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw : w.Prime) (qw : q+2 ≤ w) (ab : a+b ≤ 2)
    (pu : p ≤ 30000) (qu : q ≤ 270000) (wu : w ≤ 210000000) :
    Covers u (core u a b*p^(i+1)*q^(j+1)*w^(l+1)).properDivisors
      (target u a b*p^(i+1)*q^(j+1)*w^(l+1)) := by
  have cp := core_cp a b hu hp ul up
  have cq := coprime_step hp hq (by omega) (core_cp a b hu hq ul (by omega)) (i+1)
  have cw := coprime_step hq hw (by omega)
    (coprime_step hp hw (by omega) (core_cp a b hu hw ul (by omega)) (i+1)) (j+1)
  have lc : 10*353*355 ≤ target u a b := Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (first_power (i:=a) prime353)) (ul.trans (first_power (i:=b) hu))
  have lp := Nat.mul_le_mul lc ((by omega : 355 ≤ p).trans (first_power (i:=i) hp))
  have lq := Nat.mul_le_mul lp ((by omega : 355 ≤ q).trans (first_power (i:=j) hq))
  have b₀ := base hu ul uu ab
  have b₁ := lift b₀ hp cp (by omega) (i+1)
  have b₂ := lift b₁ hq cq (by omega) (j+1)
  exact lift b₂ hw cw (by omega) (l+1)

private theorem residue {u p q w a b i j l z : ℕ}
    (hu : Odd u) (hp : Odd p) (hq : Odd q) (hw : Odd w)
    (eq : coef u a b*geom p (i+1)*geom q (j+1)*geom w (l+1) =
      2*(core u a b*p^(i+1)*q^(j+1)*w^(l+1))+z) : z%12=6 := by
  have odd : Odd (105*353^(a+1)*u^(b+1)*p^(i+1)*q^(j+1)*w^(l+1)) :=
    Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (by decide : Odd (105:ℕ))
      (by decide : Odd (353:ℕ)).pow) hu.pow) hp.pow) hq.pow) hw.pow
  obtain ⟨k,hk⟩ := odd
  have nn : core u a b*p^(i+1)*q^(j+1)*w^(l+1) = 3*(2*k+1) := by
    rw [← hk]; unfold core; ring
  rw [nn] at eq
  unfold coef at eq
  simp only [mul_assoc] at eq
  omega

set_option maxHeartbeats 800000 in
private theorem not_weird {u p q w a b i j l : ℕ}
    (hu : u.Prime) (ul : 355 ≤ u) (hp : p.Prime) (up : u+2 ≤ p)
    (hq : q.Prime) (pq : p+2 ≤ q) (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hs : core u a b*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (hw : Nat.Weird (core u a b*p^(i+1)*q^(j+1)*w^(l+1)))
    (hd : ∀ x ∈ (core u a b*p^(i+1)*q^(j+1)*w^(l+1)).properDivisors, x.Deficient) : False := by
  let n := core u a b*p^(i+1)*q^(j+1)*w^(l+1)
  have u₀ := hu.pos
  have p₀ := hp.pos
  have q₀ := hq.pos
  have w₀ := hw₀.pos
  have cp := core_cp a b hu hp ul up
  have cq := coprime_step hp hq (by omega) (core_cp a b hu hq ul (by omega)) (i+1)
  have cw := coprime_step hq hw₀ (by omega)
    (coprime_step hp hw₀ (by omega) (core_cp a b hu hw₀ ul (by omega)) (i+1)) (j+1)
  have fact : ∑ d ∈ n.divisors, d = coef u a b*geom p (i+1)*geom q (j+1)*geom w (l+1) := by
    unfold n
    rw [(cw.pow_right (l+1)).sum_divisors_mul,(cq.pow_right (j+1)).sum_divisors_mul,
      (cp.pow_right (i+1)).sum_divisors_mul,geom_eq hp,geom_eq hq,geom_eq hw₀,core_sum a b hu ul]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have eq := fact.symm.trans excess
  have uu := clip (a:=a) (b:=b) (i:=i) (j:=j) (l:=l) up pq qw
    (eq.symm ▸ (by omega : 2*n < 2*n+(z+1)))
  obtain ⟨ab,pu,qu,wu⟩ := limits hu ul hp up hq pq hw₀ qw hs
  have cov := scale (i:=i) (j:=j) (l:=l) hu ul uu hp up hq pq hw₀ qw ab pu qu wu
  have rem := residue (hu.odd_of_ne_two (by omega)) (hp.odd_of_ne_two (by omega))
    (hq.odd_of_ne_two (by omega)) (hw₀.odd_of_ne_two (by omega)) eq
  have ok : allowed u (z+1) := by
    have cub : p^3 ≤ p^(i+1)*q^(j+1)*w^(l+1) := by
      rw [show p^3=p*p*p by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (first_power hp)
        ((by omega : p ≤ q).trans (first_power hq))) ((by omega : p ≤ w).trans (first_power hw₀))
    refine no_tail (i:=i) (y:=geom p (i+1)*geom q (j+1)*geom w (l+1)) ab (by omega : 355 ≤ p)
      ((dvd_mul_right ..).trans (dvd_mul_right ..)) ((dvd_mul_right ..).trans (dvd_mul_right ..)) cub rem ?_ ?_
    · simpa only [mul_assoc] using hs
    · simpa only [n,mul_assoc] using eq
  have bound : z+1 ≤ target u a b*p^(i+1)*q^(j+1)*w^(l+1) := by
    have pos : 0 < core u a b*p^(i+1)*q^(j+1) := by unfold core; positivity
    have ub := upper pos hw₀ cw hd excess
    unfold core at ub
    refine ub.trans ?_
    unfold target
    calc
      _ = (2*315)*(353^(a+1)*u^(b+1)*p^(i+1)*q^(j+1)*w^l) := by ring
      _ ≤ (10*w)*(353^(a+1)*u^(b+1)*p^(i+1)*q^(j+1)*w^l) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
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

end OMA.OddWeird315At353

open OMA.OddWeird315At353

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  change closes [(3,2,true),(5,1,true),(7,1,true),(353,1,false)] 355 4
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨u,b⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨p,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨q,j⟩,⟨w,l⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨ul, _, hu, _, hb, up, _, hp, _, hi, pq, _, hq, _, hj, qw, _, hw₀, _, hl, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, hx₂⟩ := fixed_slot hx₁
  obtain ⟨_, rfl, hx₃⟩ := fixed_slot hx₂
  obtain ⟨a,_,rfl,hx₄⟩ := free_slot hx₃
  obtain rfl := List.forall₂_nil_left_iff.mp hx₄
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird hu ul hp up hq pq hw₀ qw (a:=a) (b:=b) (i:=i) (j:=j) (l:=l) hs hw hd
