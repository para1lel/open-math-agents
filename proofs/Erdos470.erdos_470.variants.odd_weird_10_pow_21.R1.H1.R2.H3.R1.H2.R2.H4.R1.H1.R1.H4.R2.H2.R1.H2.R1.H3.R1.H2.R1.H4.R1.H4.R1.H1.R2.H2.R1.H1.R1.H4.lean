import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1

-- Credit: @para1lel

/-
From the divisors of 5175 we get a full interval beginning at 23, leaving
only the possible excesses 2, 7, 11 and 22. For the last lift, when the
penultimate divisor is small we need a uniform deficiency of at least 13.
Geometric bounds make this a finite check. Once we have the interval,
congruences and the final prime power equation rule out all four gaps.
-/

namespace FourPrimes

open Finset ArithmeticFunction

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 104) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [9], [1,9], [], [3,9], [1,3,9], [5,9], [15],
    [1,15], [3,5,9], [3,15], [1,3,15], [5,15], [1,5,15], [], [23], [1,23], [25], [1,25], [1,3,23],
    [3,25], [1,3,25], [5,25], [1,5,25], [9,23], [1,9,23], [9,25], [1,9,25], [1,3,9,23], [3,9,25],
    [15,23], [1,15,23], [15,25], [1,15,25], [1,3,15,23], [3,15,25], [1,3,15,25], [45], [1,45],
    [9,15,23], [3,45], [1,3,45], [5,45], [1,5,45], [1,3,23,25], [3,5,45], [9,45], [1,9,45],
    [3,5,23,25], [3,9,45], [1,3,9,45], [5,9,45], [15,45], [1,15,45], [3,5,9,45], [3,15,45],
    [1,3,15,45], [5,15,45], [1,5,15,45], [1,3,15,23,25], [23,45], [1,23,45], [25,45], [1,25,45],
    [1,3,23,45], [3,25,45], [1,3,25,45], [5,25,45], [1,5,25,45], [9,23,45], [1,9,23,45], [9,25,45],
    [1,9,25,45], [1,3,9,23,45], [3,9,25,45], [15,23,45], [1,15,23,45], [15,25,45], [1,15,25,45],
    [1,3,15,23,45], [3,15,25,45], [1,3,15,25,45], [5,15,25,45], [1,5,15,25,45], [9,15,23,45],
    [23,25,45], [1,23,25,45], [1,9,15,25,45], [3,23,25,45], [1,3,23,25,45], [5,23,25,45],
    [1,5,23,25,45], [1,5,9,15,25,45], [3,5,23,25,45], [9,23,25,45], [1,9,23,25,45]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 103) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 5175 ∧ d ≤ 45) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 104, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 5175 ∧ d ≤ 45) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 104 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 22 ≤ hi) : Limited m a (hi + a) := by
  intro t hlo hhi
  by_cases ht : t ≤ hi
  · obtain ⟨s, hd, hs⟩ := h t hlo ht
    exact ⟨s, fun d hds => ⟨(hd d hds).1, (hd d hds).2.trans ha.2.1.le⟩, hs⟩
  obtain ⟨s, hd, hs⟩ := h (t - a) (by omega) (by omega)
  have hnot : a ∉ s := fun hm => ha.2.1.not_ge (hd a hm).2
  refine ⟨insert a s, ?_, ?_⟩
  · intro d hds
    rcases mem_insert.mp hds with rfl | hm
    · exact ⟨ha.1, le_rfl⟩
    · exact ⟨(hd d hm).1, (hd d hm).2.trans ha.2.1.le⟩
  · rw [sum_insert hnot, hs]
    omega

private def Represents (m t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m) ∧ ∑ d ∈ s, d = t

private def Covers (m hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 5175 1725 := by
  have h : Limited 5175 45 103 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 69 (by decide)
  have h := extend h 75 (by decide)
  have h := extend h 115 (by decide)
  have h := extend h 207 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 345 (by decide)
  have h := extend h 575 (by decide)
  have h := extend h 1035 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 5175 ∣ m) (ht : t ≤ 103) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    Represents m t := by
  obtain ⟨s, hd, hs⟩ := seed_cover t ht hg
  exact ⟨s, fun d hds => (hd d hds).1.trans hm, hs⟩

private lemma combine {m v p x y : ℕ} (hp : 0 < p) (hv : v ∣ m) (hvp : ¬p ∣ v)
    (hx : Represents v x) (hy : Represents m y) : Represents (m*p) (x+p*y) := by
  obtain ⟨s, hd, hs⟩ := hx
  obtain ⟨u, hu, ht⟩ := hy
  have hdisj : Disjoint s (u.image (· * p)) := by
    refine disjoint_left.mpr fun d hds hdu => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hdu
    exact hvp (dvd_trans (dvd_mul_left _ _) (hd _ hds))
  refine ⟨s ∪ u.image (· * p), ?_, ?_⟩
  · intro d hds
    rcases mem_union.mp hds with hm | hm
    · exact dvd_mul_of_dvd_left ((hd d hm).trans hv) _
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    exact Nat.mul_dvd_mul_right (hu a ha) p
  · rw [sum_union hdisj, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp hab),
      ← sum_mul, ht, hs, mul_comm y]

private def Digits (p m : ℕ) : Prop :=
  ∀ t : ℕ, ∃ d, d ≤ 45 ∧ d % p = t % p ∧ Represents m d

private lemma digits_five : Digits 5 207 := by
  let f : Fin 5 → List ℕ := fun i =>
    [[], [1], [3,9], [3], [1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 207) ∧
      (f i).sum ≤ 45 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits_twenty_three : Digits 23 225 := by
  let f : Fin 23 → List ℕ := fun i =>
    [[], [1], [25], [3], [1,3], [5], [1,5], [5,25], [3,5], [9], [1,9], [9,25], [3,9], [1,3,9], [5,9],
    [15], [1,15], [3,5,9], [3,15], [1,3,15], [5,15], [1,5,15], [45]][i.val]!
  have h : ∀ i : Fin 23, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 45 ∧ (f i).sum % 23 = i.val := by decide +kernel
  intro t
  let i : Fin 23 := ⟨t % 23, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 23*p + 45 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨d,dl,de,ds⟩ := hd t
    obtain ⟨u,he⟩ := (Nat.modEq_iff_dvd' (by omega : d ≤ t)).mp de
    have ht : d + p*u = t := by omega
    have low : 23 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 23]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 5175 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 2*p + 23 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-23)/p
    let d := (t-23)%p + 23
    have hd : d < p+23 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 23 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-23) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 11 ∧ w ≠ 22) :
        Represents (m*p^e) w := by
      by_cases low : 23 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 22
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d+p+p*(u-1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p*u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := 5175 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(2*p + 23) ≤ m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private def core (b c : ℕ) := 9*5^b*23^c

private lemma prefix_good {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) :
    Good (core b c) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits_five (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 23) digits_twenty_three
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 23*23+45 ≤ 1725) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have hm : 5175 * 5^(b-2) * 23^(c-1) = 9 * 5^b * 23^c := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₂₃ : 23^c = 23^1*23^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    rw [h₅,h₂₃]; ring
  rw [hm] at h₂
  have hd : 5175 ∣ 9*5^b*23^c := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have good : Good (9 * 5^b * 23^c) := ⟨hd,_,h₂,by rw [← hm]; ring⟩
  exact good

private lemma cp {x : ℕ} (hx : x.Prime) (xl : 23 < x) (b c : ℕ) : x.Coprime (core b c) :=
  ((hx.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega) : ¬ x ∣ 9)).mul_right
    ((hx.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega) : ¬ x ∣ 5)).pow_right b)).mul_right
    ((hx.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega) : ¬ x ∣ 23)).pow_right c)

private def smallmod (M L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | fuel+1,u,v,a,b =>
    decide (0 < b ∧ b + v*L < M) ||
      smallmod M L fuel v (u%v) b ((a+M-(u/v*b)%M)%M)

private lemma smallmod_sound {M L z : ℕ} (hm : 0 < M) (hz : z ≤ L) (k u v a b : ℕ)
    (hu : M ∣ u*z+a) (hv : M ∣ v*z+b) (hc : smallmod M L k u v a b = true) : False := by
  induction k generalizing u v a b with
  | zero => simp [smallmod] at hc
  | succ k ih =>
    rw [smallmod,Bool.or_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨bp,lt⟩|h
    · have hl := Nat.le_of_dvd (Nat.add_pos_right _ bp) hv
      exact lt.not_ge (hl.trans (by rw [add_comm]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _))
    refine ih _ _ _ _ hv ?_ h
    let w := (u/v*b)%M
    have wl : w ≤ a+M := (Nat.mod_lt _ hm).le.trans (by omega)
    have hw : M ∣ u%v*z+(a+M-w) := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hv (u/v))).mpr
      have h₁ := congrArg (fun t => t*z) (Nat.mod_add_div u v)
      have h₂ : w+M*(u/v*b/M) = u/v*b := Nat.mod_add_div _ _
      have h₃ := Nat.sub_add_cancel wl
      have h₄ : u%v*z+(a+M-w)+u/v*(v*z+b) = u*z+a + M*(1+u/v*b/M) := by
        linarith only [h₁,h₂,h₃]
      rw [h₄]
      exact dvd_add hu (dvd_mul_right _ _)
    rw [Nat.dvd_iff_mod_eq_zero] at hw ⊢
    rw [Nat.add_mod,Nat.mod_mod]
    rw [Nat.add_mod] at hw
    exact hw

private def geom (p e : ℕ) := (p^(e+1)-1)/(p-1)

private lemma geom_eq {p : ℕ} (hp : p.Prime) (e : ℕ) : geom p e = sigma 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp, geom, ← geom_sum_mul_of_one_le hp.one_le,
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]

private def Q (l : ℕ) := (List.range l).filter (fun q => q.gcd 6469693230 == 1)

private def powers (cap skip p lo hi s a b : ℕ) (next : ℕ → ℕ → Bool) : Bool :=
  (List.range (hi+1)).all fun e =>
    decide (e < lo ∨ cap ≤ a*p^e*s ∨ geom p e % 3 = skip) ||
      next (a*p^e) (b*geom p e)

private def primes (cap skip low lo hi : ℕ) (ps : List ℕ) (s a b : ℕ)
    (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  ps.all fun p => decide (p ≤ low) || powers cap skip p lo hi s a b (next p)

private lemma use_power {cap skip p lo hi s a b e : ℕ} {next : ℕ → ℕ → Bool}
    (check : powers cap skip p lo hi s a b next = true) (hp : p.Prime)
    (l : lo ≤ e) (u : e ≤ hi) (size : a*p^e*s < cap) (nd : sigma 1 (p^e) % 3 ≠ skip) :
    next (a*p^e) (b*sigma 1 (p^e)) = true := by
  have h := List.all_eq_true.mp check e (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq,geom_eq hp] at h
  exact h.resolve_left (by omega)

private lemma use_prime {cap skip low lo hi s a b p e : ℕ} {ps : List ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (check : primes cap skip low lo hi ps s a b next = true) (hp : p.Prime)
    (lt : low < p) (mem : p ∈ ps) (l : lo ≤ e) (u : e ≤ hi) (size : a*p^e*s < cap)
    (nd : sigma 1 (p^e) % 3 ≠ skip) : next p (a*p^e) (b*sigma 1 (p^e)) = true := by
  have h := List.all_eq_true.mp check p mem
  rw [Bool.or_eq_true,decide_eq_true_eq] at h
  exact use_power (h.resolve_left lt.not_ge) hp l u size nd

private def gaps := [2,7,11,22]
private def test (a b : ℕ) := gaps.all (fun t => smallmod b (10^21/a) 48 b (2*a) 0 t)

private def terminal (q a b : ℕ) : Bool :=
  let D := 2*a-b
  let r := b/D+1
  decide (2*a ≤ b) || (decide (22 < b) && [2,7,11,22].all (fun t =>
    decide ((b-t)%D ≠ 0 ∧ ((b*(r+1)-t)%r^2 ≠ 0 ∨ r ≤ q ∨ r%3 = 0))))

private def narrow (p a b : ℕ) :=
  primes (10^11) 3 p 1 2 (Q 400) 1 a b (fun _ u v => decide (2*u ≤ v ∨ v+13 ≤ 2*u))

private def finalStage (p a b : ℕ) :=
  test a b || primes (10^21) 3 p 1 8 (Q 400) 37 a b terminal

private def stage (s : ℕ) (screen : Bool) (next : ℕ → ℕ → ℕ → Bool) :=
  let cap := if screen then 10^21 else 10^11
  powers cap 3 5 2 17 (23*37^2*s) 9 13 fun a b =>
   powers cap 3 23 1 9 (37^2*s) a b fun a b =>
    (screen && test a b) || primes cap 3 36 1 8 (Q 75) (37*s) a b fun x u v =>
     (screen && test u v) || primes cap 3 x 1 8 (Q 110) s u v next

private def smallCheck := stage 37 false narrow
private def fullCheck := stage (37^2) true finalStage

private lemma small_checked : smallCheck = true := by decide +kernel
private lemma full_checked : fullCheck = true := by decide +kernel

private lemma q_mem {l q : ℕ} (hq : q.Prime) (ql : 29 < q) (qu : q < l) : q ∈ Q l := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr qu, ?_⟩
  apply beq_iff_eq.mpr
  change q.Coprime 6469693230
  apply hq.coprime_iff_not_dvd.mpr
  rw [show 6469693230 = 2*3*5*7*11*13*17*19*23*29 by decide]
  simp only [hq.dvd_mul]
  intro h
  rcases h with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h) <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma mod_forbid {a b t z w : ℕ} (ha : 0 < a) (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hc : test a b = true) (hn : a*z < 10^21) (eq : b*w=2*(a*z)+t) : False := by
  have mt : t ∈ ([2,7,11,22] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
  have hb : 0 < b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at eq
    omega
  have size : z ≤ 10^21/a := by
    rw [Nat.le_div_iff_mul_le ha,mul_comm]
    exact hn.le
  have hu : b ∣ b*z+0 := by rw [add_zero]; exact dvd_mul_right _ _
  have hv : b ∣ 2*a*z+t := by rw [mul_assoc,← eq]; exact dvd_mul_right _ _
  exact smallmod_sound hb size _ _ _ _ _ hu hv (List.all_eq_true.mp hc _ mt)

private lemma represented_excess {n t : ℕ} (hn : n.Weird) (h : sigma 1 n = 2 * n + t)
    {s : Finset ℕ} (hd : s ⊆ n.properDivisors) (hs : ∑ d ∈ s, d = t) : False := by
  apply hn.2
  refine ⟨hn.1.pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have := sum_sdiff (f := fun d => d) hd
  omega

private lemma upper_one {p : ℕ} (hp : p.Prime) (u : ℕ) (pl : u + 1 ≤ p) (e : ℕ) :
    u * sigma 1 (p ^ e) ≤ (u+1) * p ^ e := by
  have bound : sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    exact Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
  have coeff : u * p ≤ (u+1) * (p - 1) := by
    have : p - 1 + 1 = p := by omega
    nlinarith [congrArg (fun x => u*x) this]
  calc
    _ = u * (sigma 1 (p ^ e) * (p - 1)) := by ring
    _ ≤ u * (p ^ e * p) := Nat.mul_le_mul_left _ bound
    _ = u * p * p ^ e := by ring
    _ ≤ (u+1) * (p - 1) * p ^ e := Nat.mul_le_mul_right _ coeff
    _ = _ := by ring

private lemma deficient_bound {n x : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hx : x ∣ n) (lt : x < n) : sigma 1 x < 2*x := by
  have hs : ∑ i ∈ x.properDivisors, i < x := hd x (Nat.mem_properDivisors.mpr ⟨hx,lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private lemma gap_excess {n t : ℕ} (hwrd : n.Weird) (ht : 0 < t)
    (hs : sigma 1 n = 2*n+t) (gr : Good n) (hu : 3*t ≤ n) :
    t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by
  by_contra! h
  have hrep : Represents n t := by
    by_cases ge : 23 ≤ t
    · obtain ⟨_,hi',cover,hhi⟩ := gr
      exact cover t ge (by linarith only [hu,hhi,Nat.zero_le n])
    exact small gr.1 (by omega) h
  obtain ⟨z,dz,st⟩ := hrep
  apply represented_excess hwrd hs _ st
  intro u h
  have ul : u ≤ t := by
    rw [← st]
    exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
  exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < n)⟩

private lemma last_power {q a b t r k : ℕ} (hc : terminal q a b = true)
    (hb : b < 2*a) (ql : 37 ≤ q) (qr : q < r)
    (hr : r.Prime) (hk : 0 < k) (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (eq : b*sigma 1 (r^k) = 2*(a*r^k)+t) : False := by
  let D := 2*a-b
  have ht' : t ∈ ([2,7,11,22] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
  simp only [terminal,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨bl,hc⟩ := hc.resolve_left hb.not_ge
  have hD : D+b = 2*a := Nat.sub_add_cancel hb.le
  have dp : 0 < D := Nat.sub_pos_of_lt hb
  obtain ⟨h₁,h₂⟩ := hc t ht'
  change (b-t)%D ≠ 0 at h₁
  change (b*(b/D+1+1)-t)%(b/D+1)^2 ≠ 0 ∨ b/D+1 ≤ q ∨ (b/D+1)%3 = 0 at h₂
  rcases k with _|_|v
  · omega
  · rw [pow_one,sigma_prime hr] at eq
    apply h₁
    rw [← Nat.dvd_iff_mod_eq_zero]
    refine ⟨r, Nat.sub_eq_of_eq_add ?_⟩
    linarith only [eq,congrArg (fun u => u*r) hD]
  have lo : b < D*r := by
    by_contra! bad
    have prev : 1 ≤ ∑ i ∈ range v.succ, r^i := by
      simpa using single_le_sum (f:=fun i => r^i) (fun _ _ => Nat.zero_le _)
        (show 0 ∈ range v.succ by simp)
    rw [sigma_one_apply_prime_pow hr,sum_range_succ,sum_range_succ _ v.succ] at eq
    have hh : t < b := by omega
    change b*((∑ i ∈ range v.succ, r^i)+r^v.succ+r^v.succ.succ) =
      2*(a*r^v.succ.succ)+t at eq
    have hD' := congrArg (fun u => u*r^v.succ.succ) hD
    change (D+b)*r^v.succ.succ=2*a*r^v.succ.succ at hD'
    rw [pow_succ r v.succ] at eq hD'
    linarith only [eq, Nat.mul_le_mul_left b prev,hh,Nat.mul_le_mul_right (r^v.succ) bad,hD']
  have hi : D*(r-1) < b := by
    by_contra! bad
    have upper := Nat.mul_le_mul_left b (upper_one hr (r-1) (by have := hr.one_lt; omega) v.succ.succ)
    have tt : 0 < (r-1)*t := Nat.mul_pos (Nat.sub_pos_of_lt hr.one_lt) (by omega)
    change b*sigma 1 (r^v.succ.succ) = 2*(a*r^v.succ.succ)+t at eq
    linarith only [tt,upper,Nat.mul_le_mul_right (r^v.succ.succ) bad,
      congrArg (fun u => u*(r-1)) eq,congrArg (fun u => u*(r-1)*r^v.succ.succ) hD]
  have rh : b/D+1 = r := by
    have lo' := (Nat.div_lt_iff_lt_mul dp).mpr (by rwa [mul_comm] : b < r*D)
    have hi' := (Nat.le_div_iff_mul_le dp).mpr (by rw [mul_comm]; exact hi.le : (r-1)*D ≤ b)
    omega
  rw [rh] at h₂
  have nd : r%3 ≠ 0 := by
    intro h
    have h₃ := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  apply h₂.resolve_right (by omega)
  rw [← Nat.dvd_iff_mod_eq_zero]
  have h₀ : r^2 ∣ 2*(a*r^v.succ.succ) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow r (by omega)) _) _
  have h₃ : sigma 1 (r^v.succ.succ) = (r+1) + r^2*(∑ i ∈ range v.succ, r^i) := by
    rw [sigma_one_apply_prime_pow hr,sum_range_succ',sum_range_succ' _ v.succ]
    simp only [pow_zero,pow_succ,← sum_mul]
    ring
  rw [h₃,mul_add] at eq
  have hl : t ≤ b*(r+1) := le_trans (by omega : t ≤ b) (Nat.le_mul_of_pos_right _ (by omega))
  apply (Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_right (dvd_mul_right (r^2) (∑ i ∈ range v.succ, r^i)) b)).mpr
  rw [← Nat.sub_add_comm hl,eq,Nat.add_sub_cancel]
  exact h₀

private lemma core_lower {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) : 5175 ≤ core b c :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
    (Nat.pow_le_pow_right (by decide : 0 < 23) hc)

private lemma core_sigma (b c : ℕ) :
    sigma 1 (core b c) = 13*sigma 1 (5^b)*sigma 1 (23^c) := by
  have h₁ := ((by decide : Nat.Coprime 9 23).mul_left
    ((by decide : Nat.Coprime 5 23).pow_left b)).pow_right c
  have h₂ := (by decide : Nat.Coprime 9 5).pow_right b
  have h₃ : sigma 1 9 = 13 := by
    rw [show 9 = (3:ℕ)^2 from rfl, sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide
  rw [core,isMultiplicative_sigma.map_mul_of_coprime h₁,
    isMultiplicative_sigma.map_mul_of_coprime h₂,h₃]

private lemma upper {b c x p q r f i j k : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 37 ≤ x) (pl : 41 ≤ p) (xp : x < p) (pq : p < q) (qr : q < r)
    (h : 2*(core b c*x^f*p^i*q^j*r^k) <
      sigma 1 (core b c)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) :
    x < 75 ∧ p < 110 ∧ q < 400 := by
  rw [core_sigma] at h
  unfold core at h
  have g := Nat.mul_le_mul (Nat.mul_le_mul_left 13 (upper_one (by decide : Nat.Prime 5) 4 le_rfl b))
    (upper_one (by decide : Nat.Prime 23) 22 le_rfl c)
  have u {X P Q : ℕ} (a : X+1 ≤ x) (d : P+1 ≤ p) (e : Q+1 ≤ q) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g
      (upper_one hx X a f)) (upper_one hp P d i)) (upper_one hq Q e j))
      (upper_one hr Q (e.trans qr.le) k)
  refine ⟨?_,?_,?_⟩
  · by_contra! a
    linarith only [h,u (X:=74) (P:=74) (Q:=74) a (by omega) (by omega),
      Nat.zero_le (9*5^b*23^c*x^f*p^i*q^j*r^k)]
  · by_contra! a
    linarith only [h,u (X:=36) (P:=109) (Q:=109) xl a (by omega),
      Nat.zero_le (9*5^b*23^c*x^f*p^i*q^j*r^k)]
  · by_contra! a
    linarith only [h,u (X:=36) (P:=40) (Q:=399) xl pl a,
      Nat.zero_le (9*5^b*23^c*x^f*p^i*q^j*r^k)]

private lemma exp_bound {v u : ℕ} (vl : 37 ≤ v) (sz : 5175*37^3*v^u < 10^21) : u ≤ 8 := by
  by_contra! h
  have bad := (Nat.pow_le_pow_right (by decide : 0 < 37) h).trans (Nat.pow_le_pow_left vl u)
  exact (by decide : ¬5175*37^3*37^9 < 10^21) ((Nat.mul_le_mul_left _ bad).trans_lt sz)

private lemma descend {b c x p f i s : ℕ} {screen : Bool} {next : ℕ → ℕ → ℕ → Bool}
    (checked : stage s screen next = true) (hb : 2 ≤ b) (hc : 1 ≤ c)
    (hx : x.Prime) (hp : p.Prime) (xl : 37 ≤ x) (xp : x < p) (xu : x < 75) (pu : p < 110)
    (hf : 0 < f) (hi : 0 < i) (fu : f ≤ 8) (iu : i ≤ 8)
    (hn : core b c*37^4 < 10^21)
    (sz : core b c*x^f*p^i*s < if screen then 10^21 else 10^11) :
    (screen = true ∧ test (core b c) (sigma 1 (core b c)) = true) ∨
    (screen = true ∧ test (core b c*x^f) (sigma 1 (core b c)*sigma 1 (x^f)) = true) ∨
    next p (core b c*x^f*p^i) (sigma 1 (core b c)*sigma 1 (x^f)*sigma 1 (p^i)) = true := by
  have bu : b ≤ 17 := by
    by_contra! bad
    have bl := Nat.pow_le_pow_right (by decide : 0 < 5) bad
    have cl := Nat.pow_le_pow_right (by decide : 0 < 23) hc
    exact (by decide : ¬9*5^18*23^1*37^4 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ bl) cl)).trans_lt hn)
  have cu : c ≤ 9 := by
    by_contra! bad
    have bl := Nat.pow_le_pow_right (by decide : 0 < 5) hb
    have cl := Nat.pow_le_pow_right (by decide : 0 < 23) bad
    exact (by decide : ¬9*5^2*23^10*37^4 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ bl) cl)).trans_lt hn)
  let cap : ℕ := if screen then 10^21 else 10^11
  have sx : core b c*x^f*(37*s) < cap := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      ((xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)))).trans_lt sz
  have sc : 9*5^b*23^c*(37^2*s) < cap := by
    rw [pow_two,mul_assoc 37,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (xl.trans (Nat.le_self_pow hf.ne' x)))).trans_lt sx
  have sb : 9*5^b*(23*37^2*s) < cap := by
    rw [mul_assoc 23,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : c ≠ 0) 23))).trans_lt sc
  dsimp only [stage] at checked
  have t₁ := use_power checked (by decide : Nat.Prime 5) hb bu sb (by omega)
  have t₂ := use_power t₁ (by decide : Nat.Prime 23) hc cu sc (by omega)
  rw [core_sigma]
  rw [Bool.or_eq_true,Bool.and_eq_true] at t₂
  rcases t₂ with h|h
  · exact Or.inl h
  have t₃ := use_prime h hx xl (q_mem hx (by omega) xu) hf fu sx (by omega)
  rw [Bool.or_eq_true,Bool.and_eq_true] at t₃
  exact Or.inr (t₃.imp_right fun g => use_prime g hp xp (q_mem hp (by omega) pu) hi iu sz (by omega))

private lemma room {m s r k t : ℕ}
    (hr : r.Prime) (rl : 37 ≤ r) (eq : s*sigma 1 (r^k) = 2*(m*r^k)+t)
    (ht : 0 < t) (hm : 10000 ≤ m) (better : s+13 ≤ 2*m) : 3*(2*r+23) ≤ m := by
  have hi' : 13*r < 2*m := by
    have upper := Nat.mul_le_mul_left s (upper_one hr (r-1) (by omega) k)
    have tt : 0 < (r-1)*t := Nat.mul_pos (by omega) ht
    have ur := congrArg (fun v => (r-1)*v) eq
    have hu : (r-1)+1 = r := by omega
    rw [hu] at upper
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r^k))
    linarith only [upper,tt,ur,Nat.mul_le_mul_right (r*r^k) better,
      congrArg (fun y => y*(m*r^k)) hu]
  omega

private lemma exclude {b c x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (low : 33 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core b c*x^f*p^i*q^j*r^k < 10^21)
    (hwrd : (core b c*x^f*p^i*q^j*r^k).Weird)
    (hdef : ∀ u ∈ (core b c*x^f*p^i*q^j*r^k).properDivisors, u.Deficient) : False := by
  have xl : 37 ≤ x := by
    by_contra! h
    interval_cases x <;> norm_num at hx
  have pl : 41 ≤ p := by
    have hh : 38 ≤ p := by omega
    by_contra! h
    interval_cases p <;> norm_num at hp
  have cx := cp hx (by omega) b c
  have cp' := (cp hp (by omega) b c).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((cp hq (by omega) b c).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((cp hr (by omega) b c).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core b c*x^f*p^i*q^j
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hwrd.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have cl := core_lower hb hc
  have x1 := xl.trans (Nat.le_self_pow hf.ne' x)
  have p1 := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have q1 := (xl.trans (xp.trans pq).le).trans (Nat.le_self_pow hj.ne' q)
  have r1 := (xl.trans (xp.trans (pq.trans qr)).le).trans (Nat.le_self_pow hk.ne' r)
  have a1 := Nat.mul_le_mul cl x1
  have a2 := Nat.mul_le_mul a1 p1
  have a3 : 5175*37*37*37 ≤ m := Nat.mul_le_mul a2 q1
  have ms := deficient_bound hdef (dvd_mul_right m (r^k))
    (lt_mul_of_one_lt_right (by omega) (by omega : 1 < r^k))
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have hu : 3*t ≤ m*r^k := by
    have bound := Nat.mul_le_mul ms.le (upper_one hr 28 (by omega) k)
    change sigma 1 m * (28*sigma 1 (r^k)) ≤ 2*m*(29*r^k) at bound
    linarith only [eq,bound,Nat.zero_le (m*r^k)]
  unfold m at eq ms
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp'.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq ms
  obtain ⟨xu,pu,qu⟩ := upper (b:=b) (c:=c) (f:=f) (i:=i) (j:=j) (k:=k) hx hp hq hr xl pl xp pq qr
    (by rw [eq]; exact Nat.lt_add_of_pos_right ht)
  have hn₀ : core b c*37^4 < 10^21 := by
    rw [show (37:ℕ)^4=37*37*37*37 by decide,← mul_assoc,← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ x1) p1) q1) r1).trans_lt hn
  have fu := exp_bound xl (u:=f) (by
    rw [show 5175*37^3*x^f = 5175*x^f*37*37*37 by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ cl) p1) q1) r1).trans_lt hn)
  have iu := exp_bound (xl.trans xp.le) (u:=i) (by
    rw [show 5175*37^3*p^i = 5175*37*p^i*37*37 by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ a1) q1) r1).trans_lt hn)
  have gl := prefix_good hb hc
  have gx := gl.mul hx cx (by omega) f
  have gp := gx.mul hp cp' (by omega) i
  have gq : Good m := gp.mul hq cq (by omega) j
  have ru : 3*(2*r+23) ≤ m := by
    by_cases large : 10^11 ≤ m
    · have cap : r < 10^10 := by
        by_contra! bad
        exact (by decide : ¬(10:ℕ)^11*10^10 < 10^21)
          ((Nat.mul_le_mul large (bad.trans (Nat.le_self_pow hk.ne' r))).trans_lt hn)
      omega
    have sz : core b c*x^f*p^i*37 < 10^11 :=
      (Nat.mul_le_mul_left _ q1).trans_lt (lt_of_not_ge large)
    have tab := descend (s:=37) (screen:=false) (next:=narrow) small_checked hb hc hx hp xl xp xu pu
      hf hi fu iu hn₀ sz
    simp only [Bool.false_eq_true,false_and,false_or] at tab
    have ju : j ≤ 2 := by
      by_contra! bad
      have sq := (Nat.pow_le_pow_right (by decide : 0 < 37) bad).trans
        (Nat.pow_le_pow_left (xl.trans (xp.trans pq).le) j)
      exact large ((by decide : 10^11 ≤ (5175:ℕ)*37*37*37^3).trans (Nat.mul_le_mul a2 sq))
    have cap : core b c*x^f*p^i*q^j*1 < 10^11 := by
      rw [mul_one]; exact lt_of_not_ge large
    have tm := use_prime tab hq pq (q_mem hq (by omega) qu) hj ju cap (by omega)
    rw [decide_eq_true_eq] at tm
    exact room hr (by omega) eq ht (by exact le_trans (by decide) a3) (tm.resolve_left ms.not_ge)
  have gr : Good (m*r^k) := gq.mul hr cr ru k
  have gap := gap_excess hwrd ht hs gr hu
  have sz : core b c*x^f*p^i*37^2 < 10^21 := by
    rw [pow_two,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ q1) r1).trans_lt hn
  have tab := descend (s:=37^2) (screen:=true) (next:=finalStage) full_checked hb hc hx hp xl xp xu pu
    hf hi fu iu hn₀ sz
  rcases tab with ⟨_,h⟩|⟨_,h⟩|h
  · simp only [mul_assoc] at hn eq
    exact mod_forbid (by omega : 0 < core b c) gap h hn eq
  · rw [mul_assoc _ (q^j),mul_assoc _ (p^i)] at hn eq
    rw [mul_assoc _ (sigma 1 (q^j)),mul_assoc _ (sigma 1 (p^i))] at eq
    exact mod_forbid (by omega : 0 < core b c*x^f) gap h hn eq
  rw [finalStage,Bool.or_eq_true] at h
  rcases h with h|h
  · rw [mul_assoc _ (q^j)] at hn eq
    rw [mul_assoc _ (sigma 1 (q^j))] at eq
    exact mod_forbid (by omega : 0 < core b c*x^f*p^i) gap h hn eq
  have ju := exp_bound (xl.trans (xp.trans pq).le) (u:=j) (by
    rw [show 5175*37^3*q^j = 5175*37*37*q^j*37 by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ a2) r1).trans_lt hn)
  have cap := (Nat.mul_le_mul_left (core b c*x^f*p^i*q^j) r1).trans_lt hn
  have tm := use_prime h hq pq (q_mem hq (by omega) qu) hj ju cap (by omega)
  exact last_power tm ms (by omega) qr hr hk gap eq

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1.H4 := by
  intro xs ys h _
  obtain ⟨slot,hy,hl⟩ := h
  rcases ys with _ | ⟨⟨x,f⟩,ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨xl,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain rfl := List.forall₂_nil_left_iff.mp s₃
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 23 = w := hc.2.1
  obtain rfl : 2 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hf hi hj hk hx hp hq hr xl
    (by omega) (by omega) (by omega) hn hw hdef
