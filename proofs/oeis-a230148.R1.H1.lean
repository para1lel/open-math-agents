import OMAReductions.R_oeis_a230148_R1

namespace AbundancyChain

open ArithmeticFunction

private def hits : List ℕ := [397575,3145425129,7096702977,53164445037705,130468907286855,1229923663366167,2774951736355071]
private abbrev limit : ℕ := 10^24

-- Trial divisors only choose the order of the search. Failure to find one rejects the certificate.
set_option maxRecDepth 100000 in
private def trials : List Nat.Primes := [
  ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩,
  ⟨11, by norm_num⟩, ⟨13, by norm_num⟩, ⟨17, by norm_num⟩, ⟨19, by norm_num⟩,
  ⟨23, by norm_num⟩, ⟨29, by norm_num⟩, ⟨31, by norm_num⟩, ⟨37, by norm_num⟩,
  ⟨41, by norm_num⟩, ⟨43, by norm_num⟩, ⟨47, by norm_num⟩, ⟨53, by norm_num⟩,
  ⟨61, by norm_num⟩, ⟨67, by norm_num⟩, ⟨79, by norm_num⟩, ⟨83, by norm_num⟩,
  ⟨97, by norm_num⟩, ⟨107, by norm_num⟩, ⟨127, by norm_num⟩, ⟨137, by norm_num⟩,
  ⟨151, by norm_num⟩, ⟨163, by norm_num⟩, ⟨167, by norm_num⟩, ⟨181, by norm_num⟩,
  ⟨331, by norm_num⟩, ⟨379, by norm_num⟩, ⟨431, by norm_num⟩, ⟨547, by norm_num⟩,
  ⟨701, by norm_num⟩, ⟨757, by norm_num⟩, ⟨911, by norm_num⟩, ⟨1093, by norm_num⟩,
  ⟨1597, by norm_num⟩, ⟨1723, by norm_num⟩, ⟨1871, by norm_num⟩, ⟨3851, by norm_num⟩,
  ⟨5419, by norm_num⟩, ⟨19531, by norm_num⟩, ⟨45319, by norm_num⟩, ⟨398581, by norm_num⟩,
  ⟨797161, by norm_num⟩, ⟨12207031, by norm_num⟩, ⟨305175781, by norm_num⟩, ⟨1001523179, by norm_num⟩]

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geom p e + p^(e+1)

private theorem geom_eq (p : Nat.Primes) (e : ℕ) : sigma 1 (p.val^e) = geom p e := by
  rw [sigma_one_apply_prime_pow p.property]
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [Finset.sum_range_succ, ih, geom]

private def search : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | depth+1, m, a, b =>
    let den := b / b.gcd a
    if a < b ∨ limit < m*den ∨ m.gcd den ≠ 1 then true
    else if a = b then decide (m ∈ hits)
    else match trials.find? (fun p => den % p.val == 0) with
      | none => false
      | some p => (List.range (Nat.log p.val (limit / m))).all fun i =>
        let power := p.val^(i+1)
        search depth (m*power) (a*power) (b*geom p.val (i+1))

private theorem den_dvd {a b t : ℕ} (hb : 0 < b) (h : b * sigma 1 t = a*t) :
    b / b.gcd a ∣ t := by
  let g := b.gcd a
  have hg : 0 < g := Nat.gcd_pos_of_pos_left a hb
  have hb' : b / g * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have ha' : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have h' : (b/g * sigma 1 t) * g = (a/g * t) * g := by
    calc _ = (b/g*g)*sigma 1 t := by ring
         _ = (a/g*g)*t := by rw [hb', ha', h]
         _ = _ := by ring
  have hc := Nat.eq_of_mul_eq_mul_right hg h'
  exact (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left (hc ▸ dvd_mul_right _ _)

private theorem sound (depth m a b t : ℕ) (hm : 0 < m) (hb : 0 < b) (ht : 0 < t)
    (hsize : m*t ≤ limit) (hcop : m.Coprime t) (heq : b*sigma 1 t = a*t)
    (hc : search depth m a b = true) : m*t ∈ hits := by
  induction depth generalizing m a b t with
  | zero => simp [search] at hc
  | succ depth ih =>
    have hd := den_dvd hb heq
    have hv : t ≤ sigma 1 t := by rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
    have hab : b ≤ a := le_of_mul_le_mul_right ((Nat.mul_le_mul_left b hv).trans_eq heq) ht
    have hbound := (Nat.mul_le_mul_left m (Nat.le_of_dvd ht hd)).trans hsize
    have hgood : m.gcd (b / b.gcd a) = 1 := hcop.coprime_dvd_right hd
    simp only [search, not_lt.mpr hab, not_lt.mpr hbound, hgood, ne_eq, not_true_eq_false, or_self, if_false] at hc
    split at hc
    · rename_i he
      have he' : sigma 1 t = t := Nat.eq_of_mul_eq_mul_left hb (he ▸ heq)
      have ht1 : t = 1 := by
        by_contra! hn
        have hx := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.one_mem_properDivisors_iff_one_lt.mpr (show 1 < t by omega))
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at he'
        change 1 ≤ ∑ i ∈ t.properDivisors, i at hx
        omega
      simpa [ht1] using (of_decide_eq_true hc : m ∈ hits)
    · split at hc
      · contradiction
      · rename_i p hp
        have hmod := List.find?_some (p := fun x : Nat.Primes => (b / b.gcd a) % x.val == 0) hp
        have hpt : p.val ∣ t := dvd_trans (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)) hd
        obtain ⟨e, u, hnu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht.ne' p.val p.property.ne_one
        cases e with
        | zero => simp_all
        | succ e =>
          have hu : 0 < u := Nat.pos_of_mul_pos_left ht
          have hpow := pow_pos p.property.pos (e+1)
          have hpm : m * p.val^(e+1) ≤ limit := by
            exact (Nat.le_mul_of_pos_right _ hu).trans (by simpa [Nat.mul_assoc] using hsize)
          have hdiv : p.val^(e+1) ≤ limit/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm] using hpm)
          have he := (Nat.le_log_iff_pow_le p.property.one_lt (by omega)).mpr hdiv
          have hbranch := List.all_eq_true.mp hc e (List.mem_range.mpr (show e < Nat.log p.val (limit/m) by omega))
          have hpu := (p.property.coprime_iff_not_dvd.mpr hnu).pow_left (e+1)
          rw [isMultiplicative_sigma.map_mul_of_coprime hpu, geom_eq] at heq
          have hgeom : 0 < geom p.val (e+1) := by rw [← geom_eq p]; exact sigma_pos _ _ hpow.ne'
          simpa [Nat.mul_assoc] using ih (m*p.val^(e+1)) (a*p.val^(e+1)) (b*geom p.val (e+1)) u
            (Nat.mul_pos hm hpow) (Nat.mul_pos hb hgeom) hu (by simpa [Nat.mul_assoc] using hsize)
            ((hcop.coprime_dvd_right (dvd_mul_left ..)).mul_left hpu) (by simpa [Nat.mul_assoc] using heq) hbranch

private theorem enumeration : search 10 1 1024 513 = true := by decide +kernel

end AbundancyChain

theorem OMA.solution : OMA.R_oeis_a230148_R1.H1 := by
  intro n hn hlim heq
  have h := AbundancyChain.sound 10 1 1024 513 n (by decide) (by decide) hn
    (by simpa only [one_mul, AbundancyChain.limit] using hlim) (Nat.coprime_one_left n) heq AbundancyChain.enumeration
  simpa [AbundancyChain.hits] using h

