import OMAReductions.R_oeis_a046704_R1

-- Step oeis-a046704.R1.H3: hypothesis H3 of reduction oeis-a046704.R1
-- Credit: @para1lel

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

namespace SelbergA046704

private def sqf (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter Squarefree

private noncomputable def selV (z : ℕ) : ℝ :=
  ∑ d ∈ sqf z, (1 : ℝ) / (Nat.totient d : ℝ)

private noncomputable def selS (z d : ℕ) : ℝ :=
  ∑ m ∈ (sqf (z / d)).filter (fun m => Nat.Coprime m d), (1 : ℝ) / (Nat.totient m : ℝ)

private noncomputable def selLam (z d : ℕ) : ℝ :=
  if d ∈ sqf z then
    (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) / (Nat.totient d : ℝ) * selS z d / selV z
  else 0

private lemma one_mem_sqf {z : ℕ} (hz : 1 ≤ z) : 1 ∈ sqf z := by
  simp only [sqf, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨le_rfl, hz⟩, squarefree_one⟩

private lemma pos_of_mem_sqf {z d : ℕ} (hd : d ∈ sqf z) : 0 < d := by
  simp only [sqf, Finset.mem_filter, Finset.mem_Icc] at hd
  omega

private lemma le_of_mem_sqf {z d : ℕ} (hd : d ∈ sqf z) : d ≤ z := by
  simp only [sqf, Finset.mem_filter, Finset.mem_Icc] at hd
  exact hd.1.2

private lemma squarefree_of_mem_sqf {z d : ℕ} (hd : d ∈ sqf z) : Squarefree d := by
  simp only [sqf, Finset.mem_filter] at hd
  exact hd.2

private lemma totient_pos_of_pos {d : ℕ} (hd : 0 < d) : (0 : ℝ) < (Nat.totient d : ℝ) := by
  exact_mod_cast Nat.totient_pos.mpr hd

private lemma one_le_selV {z : ℕ} (hz : 1 ≤ z) : 1 ≤ selV z := by
  unfold selV
  have h1 : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ ∑ d ∈ sqf z, (1 : ℝ) / (Nat.totient d : ℝ) := by
    refine Finset.single_le_sum (f := fun d => (1 : ℝ) / (Nat.totient d : ℝ))
      (fun d _ => by positivity) (one_mem_sqf hz)
  simpa using h1

private lemma selV_pos {z : ℕ} (hz : 1 ≤ z) : 0 < selV z :=
  lt_of_lt_of_le zero_lt_one (one_le_selV hz)

private lemma log_add_one_le_harmonic (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / (k : ℝ) := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hIcc : Finset.Icc 1 (z + 1) = insert (z + 1) (Finset.Icc 1 z) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hz1 : (0 : ℝ) < (z : ℝ) + 1 := by positivity
    have hz2 : (0 : ℝ) < (z : ℝ) + 2 := by positivity
    have hstep : Real.log ((z : ℝ) + 2) - Real.log ((z : ℝ) + 1) ≤ 1 / ((z : ℝ) + 1) := by
      rw [← Real.log_div hz2.ne' hz1.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hz2 hz1)
      have heq : ((z : ℝ) + 2) / ((z : ℝ) + 1) - 1 = 1 / ((z : ℝ) + 1) := by
        field_simp
        ring
      linarith
    push_cast
    have h12 : (z : ℝ) + 1 + 1 = (z : ℝ) + 2 := by ring
    rw [h12]
    linarith

private lemma geom_sum_inv_le (p z : ℕ) (hp : 2 ≤ p) :
    ∑ e ∈ Finset.Icc 1 z, ((1 : ℝ) / (p : ℝ)) ^ e ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1m : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by
    rw [sub_pos, div_lt_one hp_pos]
    linarith
  have hmul : (1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ Finset.Icc 1 z, ((1 : ℝ) / (p : ℝ)) ^ e =
      (1 : ℝ) / (p : ℝ) - ((1 : ℝ) / (p : ℝ)) ^ (z + 1) := by
    induction z with
    | zero => simp
    | succ z ih =>
      have hIcc : Finset.Icc 1 (z + 1) = insert (z + 1) (Finset.Icc 1 z) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
      ring
  have hle : (1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ Finset.Icc 1 z, ((1 : ℝ) / (p : ℝ)) ^ e ≤
      (1 : ℝ) / (p : ℝ) := by
    rw [hmul]
    have hpow : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (z + 1) := by positivity
    linarith
  have hdiv : ((1 : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) = (1 : ℝ) / ((p : ℝ) - 1) := by
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [← hdiv, le_div_iff₀' h1m]
  exact hle

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (g : α → β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

private lemma sum_inv_primeFactors_eq_le (z : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ k ∈ (Finset.Icc 1 z).filter (fun k => k.primeFactors = P), (1 : ℝ) / (k : ℝ) ≤
      ∏ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 z).filter (fun k => k.primeFactors = ∅) ⊆ {1} := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      simp only [Finset.mem_singleton]
      by_contra hne
      have hk1 : k ≠ 1 := hne
      have hmf := Nat.minFac_prime hk1
      have hmem : k.minFac ∈ k.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hmf, Nat.minFac_dvd k, by omega⟩
      rw [hk.2] at hmem
      exact Finset.notMem_empty _ hmem
    calc
      ∑ k ∈ (Finset.Icc 1 z).filter (fun k => k.primeFactors = ∅), (1 : ℝ) / (k : ℝ)
        ≤ ∑ k ∈ ({1} : Finset ℕ), (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpP]
    let SP := (Finset.Icc 1 z).filter (fun k => k.primeFactors = P)
    have hsub : (Finset.Icc 1 z).filter (fun k => k.primeFactors = insert p P) ⊆
        (Finset.Icc 1 z ×ˢ SP).image (fun x => p ^ x.1 * x.2) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      let e := k.factorization p
      have he_pos : 1 ≤ e := by
        have hpm : p ∈ k.primeFactors := by rw [hk.2]; exact Finset.mem_insert_self p P
        have := Nat.Prime.factorization_pos_of_dvd hp hk0 (Nat.dvd_of_mem_primeFactors hpm)
        omega
      have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
      have he_le : e ≤ z := by
        have h1 : e < p ^ e := Nat.lt_pow_self hp.one_lt
        have h2 : p ^ e ≤ k := Nat.le_of_dvd (by omega) hpe_dvd
        omega
      let m := k / p ^ e
      have hkm : p ^ e * m = k := Nat.mul_div_cancel' hpe_dvd
      have hm_pos : 1 ≤ m :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
      have hm_le : m ≤ z := by
        have : m ≤ k := Nat.div_le_self k (p ^ e)
        omega
      have hnp : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hk0
      have hm_pf : m.primeFactors = P := by
        ext q
        constructor
        · intro hq
          have hqd : q ∣ k := dvd_trans (Nat.dvd_of_mem_primeFactors hq) ⟨p ^ e, by linarith⟩
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hqk : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hk0⟩
          rw [hk.2, Finset.mem_insert] at hqk
          rcases hqk with rfl | hqP
          · exact (hnp (Nat.dvd_of_mem_primeFactors hq)).elim
          · exact hqP
        · intro hqP
          have hqk : q ∈ k.primeFactors := by rw [hk.2]; exact Finset.mem_insert_of_mem hqP
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqk
          have hqd : q ∣ p ^ e * m := by rw [hkm]; exact Nat.dvd_of_mem_primeFactors hqk
          have hqne : q ≠ p := fun heq => hpP (heq ▸ hqP)
          have hcop : Nat.Coprime q (p ^ e) :=
            ((Nat.coprime_primes hqp hp).mpr hqne).pow_right e
          have hqm : q ∣ m := hcop.dvd_of_dvd_mul_left hqd
          exact Nat.mem_primeFactors.mpr ⟨hqp, hqm, by omega⟩
      refine Finset.mem_image.mpr ⟨(e, m), ?_, hkm⟩
      simp only [Finset.mem_product, Finset.mem_Icc, SP, Finset.mem_filter]
      exact ⟨⟨he_pos, he_le⟩, ⟨⟨hm_pos, hm_le⟩, hm_pf⟩⟩
    calc
      ∑ k ∈ (Finset.Icc 1 z).filter (fun k => k.primeFactors = insert p P), (1 : ℝ) / (k : ℝ)
        ≤ ∑ k ∈ (Finset.Icc 1 z ×ˢ SP).image (fun x : ℕ × ℕ => p ^ x.1 * x.2), (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ x ∈ Finset.Icc 1 z ×ˢ SP, (1 : ℝ) / ((p ^ x.1 * x.2 : ℕ) : ℝ) :=
          sum_image_le_of_nonneg (Finset.Icc 1 z ×ˢ SP) (fun x : ℕ × ℕ => p ^ x.1 * x.2)
            (fun k => (1 : ℝ) / (k : ℝ)) (fun _ => by positivity)
      _ = (∑ e ∈ Finset.Icc 1 z, ((1 : ℝ) / (p : ℝ)) ^ e) * (∑ m ∈ SP, (1 : ℝ) / (m : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          push_cast
          rw [one_div_pow, div_mul_div_comm, one_mul]
      _ ≤ ((1 : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ P, (1 : ℝ) / ((q : ℝ) - 1) := by
          refine mul_le_mul (geom_sum_inv_le p z hp.two_le) (ih hP')
            (Finset.sum_nonneg fun _ _ => by positivity) ?_
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity

private lemma squarefree_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpP]
    have hcop : Nat.Coprime p (∏ q ∈ P, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hP' q hq)).mpr (fun heq => hpP (heq ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hP'⟩

private lemma primeFactors_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).primeFactors = P := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpP]
    have hprod_ne : ∏ q ∈ P, q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hP' q hq).ne_zero
    rw [Nat.primeFactors_mul hp.ne_zero hprod_ne, hp.primeFactors, ih hP']
    ext q
    simp

private lemma totient_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Nat.totient (∏ p ∈ P, p) = ∏ p ∈ P, (p - 1) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpP, Finset.prod_insert hpP]
    have hcop : Nat.Coprime p (∏ q ∈ P, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hP' q hq)).mpr (fun heq => hpP (heq ▸ hq))
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, ih hP']

private lemma eq_prod_primeFactors_of_squarefree {d : ℕ} (hd : Squarefree d) :
    d = ∏ p ∈ d.primeFactors, p := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hfac := Nat.prod_factorization_pow_eq_self hd0
  conv_lhs => rw [← hfac]
  unfold Finsupp.prod
  rw [Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h1 : d.factorization p = 1 := by
    have hpos := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hd0
      (Nat.dvd_of_mem_primeFactors hp)
    have hle : d.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ d.factorization p := by omega
      have hsq : p * p ∣ d := by
        rw [← sq]
        exact dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd d p)
      exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.isUnit_iff.mp (hd p hsq))
    omega
  dsimp only
  rw [h1, pow_one]

private lemma inv_totient_eq_prod_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (1 : ℝ) / (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
  have hP : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have htot : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) := by
    conv_lhs => rw [eq_prod_primeFactors_of_squarefree hd]
    exact totient_prod_primes d.primeFactors hP
  rw [htot, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := (hP p hp).one_le
  rw [Nat.cast_sub hp1, Nat.cast_one, one_div]

private lemma harmonic_le_selV (z : ℕ) :
    ∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / (k : ℝ) ≤ selV z := by
  classical
  let rad : ℕ → ℕ := fun k => ∏ p ∈ k.primeFactors, p
  have hrad_mem : ∀ k ∈ Finset.Icc 1 z, rad k ∈ sqf z := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [sqf, Finset.mem_filter, Finset.mem_Icc]
    have hP : ∀ p ∈ k.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hdvd : rad k ∣ k := Nat.prod_primeFactors_dvd k
    have hpos : 0 < rad k := Finset.prod_pos fun p hp => (hP p hp).pos
    exact ⟨⟨hpos, (Nat.le_of_dvd (by omega) hdvd).trans hk.2⟩, squarefree_prod_primes _ hP⟩
  rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
  unfold selV
  refine Finset.sum_le_sum fun d hd => ?_
  have hdsq : Squarefree d := squarefree_of_mem_sqf hd
  have hP : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hsub : (Finset.Icc 1 z).filter (fun k => rad k = d) ⊆
      (Finset.Icc 1 z).filter (fun k => k.primeFactors = d.primeFactors) := by
    intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have hPk : ∀ p ∈ k.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    rw [← hk.2]
    exact (primeFactors_prod_primes k.primeFactors hPk).symm
  calc
    ∑ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = d), (1 : ℝ) / (k : ℝ)
      ≤ ∑ k ∈ (Finset.Icc 1 z).filter (fun k => k.primeFactors = d.primeFactors), (1 : ℝ) / (k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) :=
        sum_inv_primeFactors_eq_le z d.primeFactors hP
    _ = (1 : ℝ) / (Nat.totient d : ℝ) :=
        (inv_totient_eq_prod_of_squarefree hdsq).symm

private lemma log_add_one_le_selV (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ selV z :=
  (log_add_one_le_harmonic z).trans (harmonic_le_selV z)

private lemma coprime_div_of_squarefree {d e : ℕ} (hd : Squarefree d) (he : e ∣ d) :
    Nat.Coprime e (d / e) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let p := (Nat.gcd e (d / e)).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpg : p ∣ Nat.gcd e (d / e) := Nat.minFac_dvd _
  have hpe : p ∣ e := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpd : p ∣ d / e := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hsq : p * p ∣ d := by
    rw [← Nat.mul_div_cancel' he]
    exact mul_dvd_mul hpe hpd
  exact hp.ne_one (Nat.isUnit_iff.mp (hd p hsq))

private lemma sum_inv_totient_divisors_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ∑ e ∈ d.divisors, (1 : ℝ) / (Nat.totient e : ℝ) = (d : ℝ) / (Nat.totient d : ℝ) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have htd_pos : (0 : ℝ) < (Nat.totient d : ℝ) := totient_pos_of_pos hd0
  rw [eq_div_iff htd_pos.ne', Finset.sum_mul]
  have hterm : ∀ e ∈ d.divisors,
      (1 : ℝ) / (Nat.totient e : ℝ) * (Nat.totient d : ℝ) = (Nat.totient (d / e) : ℝ) := by
    intro e he
    have hed : e ∣ d := Nat.dvd_of_mem_divisors he
    have he0 : 0 < e := Nat.pos_of_dvd_of_pos hed hd0
    have hcop : Nat.Coprime e (d / e) := coprime_div_of_squarefree hd hed
    have hmul : Nat.totient d = Nat.totient e * Nat.totient (d / e) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hed]
      exact Nat.totient_mul hcop
    have hte_ne : (Nat.totient e : ℝ) ≠ 0 := (totient_pos_of_pos he0).ne'
    rw [hmul, Nat.cast_mul]
    field_simp
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ e ∈ d.divisors, (Nat.totient (d / e) : ℝ) = ∑ f ∈ d.divisors, (Nat.totient f : ℝ) := by
    refine Finset.sum_bij (fun e _ => d / e) ?_ ?_ ?_ ?_
    · intro e he
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), hd.ne_zero⟩
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he₁)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he₂)
      have hpos : 0 < d / e₁ := Nat.div_pos (Nat.le_of_dvd hd0 (Nat.dvd_of_mem_divisors he₁))
        (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he₁) hd0)
      rw [heq] at h1
      have h3 : e₁ * (d / e₂) = e₂ * (d / e₂) := by linarith
      exact Nat.eq_of_mul_eq_mul_right (heq ▸ hpos) h3
    · intro f hf
      refine ⟨d / f, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hf), hd.ne_zero⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hf) hd.ne_zero
    · intro _ _; rfl
  rw [hbij, ← Nat.cast_sum, Nat.sum_totient d]

private lemma selLam_one {z : ℕ} (hz : 1 ≤ z) : selLam z 1 = 1 := by
  unfold selLam
  rw [if_pos (one_mem_sqf hz)]
  have hS1 : selS z 1 = selV z := by
    unfold selS selV
    simp
  have hV_ne : selV z ≠ 0 := (selV_pos hz).ne'
  rw [hS1]
  simp [hV_ne]

private lemma abs_selLam_le_one (z d : ℕ) (hz : 1 ≤ z) : |selLam z d| ≤ 1 := by
  unfold selLam
  split_ifs with hd
  · have hdsq : Squarefree d := squarefree_of_mem_sqf hd
    have hd0 : 0 < d := pos_of_mem_sqf hd
    have hV_pos : 0 < selV z := selV_pos hz
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hdsq]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have hS_nonneg : 0 ≤ selS z d := Finset.sum_nonneg fun _ _ => by positivity
    have hfrac_nonneg : 0 ≤ (d : ℝ) / (Nat.totient d : ℝ) := by positivity
    have hprod_le : (d : ℝ) / (Nat.totient d : ℝ) * selS z d ≤ selV z := by
      rw [← sum_inv_totient_divisors_of_squarefree hdsq]
      unfold selS
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      let T := d.divisors ×ˢ ((sqf (z / d)).filter (fun m => Nat.Coprime m d))
      have hterm : ∀ x ∈ T,
          (1 : ℝ) / (Nat.totient x.1 : ℝ) * ((1 : ℝ) / (Nat.totient x.2 : ℝ)) =
            (1 : ℝ) / (Nat.totient (x.1 * x.2) : ℝ) := by
        intro x hx
        simp only [T, Finset.mem_product, Finset.mem_filter] at hx
        have he_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hx.1
        have hcop : Nat.Coprime x.1 x.2 := (hx.2.2.coprime_dvd_right he_dvd).symm
        rw [Nat.totient_mul hcop, Nat.cast_mul, div_mul_div_comm, one_mul]
      rw [Finset.sum_congr rfl hterm]
      have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (T : Set (ℕ × ℕ)) := by
        intro x hx y hy heq
        simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_filter] at hx hy
        have hx1 : x.1 ∣ d := Nat.dvd_of_mem_divisors hx.1
        have hy1 : y.1 ∣ d := Nat.dvd_of_mem_divisors hy.1
        have hgx : Nat.gcd (x.1 * x.2) d = x.1 := by
          rw [Nat.Coprime.gcd_mul_right_cancel x.1 hx.2.2]
          exact Nat.gcd_eq_left hx1
        have hgy : Nat.gcd (y.1 * y.2) d = y.1 := by
          rw [Nat.Coprime.gcd_mul_right_cancel y.1 hy.2.2]
          exact Nat.gcd_eq_left hy1
        dsimp only at heq
        have h1 : x.1 = y.1 := by rw [← hgx, heq, hgy]
        have hx1_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hx1 hd0
        have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (h1 ▸ heq)
        exact Prod.ext h1 h2
      have hmaps : T.image (fun x => x.1 * x.2) ⊆ sqf z := by
        intro k hk
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        simp only [T, Finset.mem_product, Finset.mem_filter] at hx
        have he_dvd : x.1 ∣ d := Nat.dvd_of_mem_divisors hx.1
        have he_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos he_dvd hd0
        have he_le : x.1 ≤ d := Nat.le_of_dvd hd0 he_dvd
        have hm_pos : 0 < x.2 := pos_of_mem_sqf hx.2.1
        have hm_le : x.2 ≤ z / d := le_of_mem_sqf hx.2.1
        have hcop : Nat.Coprime x.1 x.2 := (hx.2.2.coprime_dvd_right he_dvd).symm
        have he_sq : Squarefree x.1 := hdsq.squarefree_of_dvd he_dvd
        have hm_sq : Squarefree x.2 := squarefree_of_mem_sqf hx.2.1
        simp only [sqf, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.mul_pos he_pos hm_pos, ?_⟩, (Nat.squarefree_mul hcop).mpr ⟨he_sq, hm_sq⟩⟩
        calc x.1 * x.2 ≤ d * (z / d) := Nat.mul_le_mul he_le hm_le
          _ ≤ z := Nat.mul_div_le z d
      rw [← Finset.sum_image (f := fun k => (1 : ℝ) / (Nat.totient k : ℝ)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)
    have hrearr : (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) / (Nat.totient d : ℝ) * selS z d / selV z =
        (ArithmeticFunction.moebius d : ℝ) * (((d : ℝ) / (Nat.totient d : ℝ) * selS z d) / selV z) := by
      ring
    calc
      |(ArithmeticFunction.moebius d : ℝ) * (d : ℝ) / (Nat.totient d : ℝ) * selS z d / selV z|
        = |(ArithmeticFunction.moebius d : ℝ)| *
            (((d : ℝ) / (Nat.totient d : ℝ) * selS z d) / selV z) := by
          rw [hrearr, abs_mul, abs_div, abs_of_pos hV_pos,
            abs_of_nonneg (mul_nonneg hfrac_nonneg hS_nonneg)]
      _ = ((d : ℝ) / (Nat.totient d : ℝ) * selS z d) / selV z := by rw [hmu, one_mul]
      _ ≤ selV z / selV z := div_le_div_of_nonneg_right hprod_le hV_pos.le
      _ = 1 := div_self hV_pos.ne'
  · simp

private lemma sum_moebius_divisors_real (t : ℕ) :
    ∑ r ∈ t.divisors, (ArithmeticFunction.moebius r : ℝ) = if t = 1 then 1 else 0 := by
  have hZ : ∑ r ∈ t.divisors, ArithmeticFunction.moebius r = if t = 1 then (1 : ℤ) else 0 := by
    have h1 := ArithmeticFunction.coe_mul_zeta_apply (f := (ArithmeticFunction.moebius : ArithmeticFunction ℤ)) (x := t)
    rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at h1
    exact h1.symm
  rw [← Int.cast_sum, hZ]
  split_ifs <;> simp

private lemma selberg_inner_sum {z e : ℕ} (hz : 1 ≤ z) (he : e ∈ sqf z) :
    ∑ d ∈ (sqf z).filter (e ∣ ·), selLam z d / (d : ℝ) =
      (ArithmeticFunction.moebius e : ℝ) / ((Nat.totient e : ℝ) * selV z) := by
  have he_pos : 0 < e := pos_of_mem_sqf he
  have he_le : e ≤ z := le_of_mem_sqf he
  have he_sq : Squarefree e := squarefree_of_mem_sqf he
  let A := (sqf (z / e)).filter (fun r => Nat.Coprime r e)
  have hbij : ∑ d ∈ (sqf z).filter (e ∣ ·), selLam z d / (d : ℝ) =
      ∑ r ∈ A, selLam z (e * r) / ((e * r : ℕ) : ℝ) := by
    symm
    refine Finset.sum_bij (fun r _ => e * r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [A, Finset.mem_filter] at hr
      have hr_pos : 0 < r := pos_of_mem_sqf hr.1
      have hr_le : r ≤ z / e := le_of_mem_sqf hr.1
      have hr_sq : Squarefree r := squarefree_of_mem_sqf hr.1
      simp only [Finset.mem_filter, sqf, Finset.mem_Icc]
      refine ⟨⟨⟨Nat.mul_pos he_pos hr_pos, ?_⟩,
        (Nat.squarefree_mul hr.2.symm).mpr ⟨he_sq, hr_sq⟩⟩, dvd_mul_right e r⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le he_pos).mp hr_le
    · intro r₁ _ r₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left he_pos heq
    · intro d hd
      simp only [Finset.mem_filter] at hd
      refine ⟨d / e, ?_, Nat.mul_div_cancel' hd.2⟩
      have hd_pos : 0 < d := pos_of_mem_sqf hd.1
      have hd_le : d ≤ z := le_of_mem_sqf hd.1
      have hd_sq : Squarefree d := squarefree_of_mem_sqf hd.1
      simp only [A, Finset.mem_filter, sqf, Finset.mem_Icc]
      refine ⟨⟨⟨Nat.div_pos (Nat.le_of_dvd hd_pos hd.2) he_pos,
        Nat.div_le_div_right hd_le⟩,
        hd_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hd.2)⟩,
        (coprime_div_of_squarefree hd_sq hd.2).symm⟩
    · intro _ _; rfl
  rw [hbij]
  have hfactor : ∀ r ∈ A,
      selLam z (e * r) / ((e * r : ℕ) : ℝ) =
        ((ArithmeticFunction.moebius e : ℝ) / ((Nat.totient e : ℝ) * selV z)) *
          ((ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ) * selS z (e * r)) := by
    intro r hr
    simp only [A, Finset.mem_filter] at hr
    have hr_pos : 0 < r := pos_of_mem_sqf hr.1
    have hr_le : r ≤ z / e := le_of_mem_sqf hr.1
    have hr_sq : Squarefree r := squarefree_of_mem_sqf hr.1
    have her_mem : e * r ∈ sqf z := by
      simp only [sqf, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos he_pos hr_pos, ?_⟩,
        (Nat.squarefree_mul hr.2.symm).mpr ⟨he_sq, hr_sq⟩⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le he_pos).mp hr_le
    unfold selLam
    rw [if_pos her_mem]
    have hmu_mul : ArithmeticFunction.moebius (e * r) =
        ArithmeticFunction.moebius e * ArithmeticFunction.moebius r :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hr.2.symm
    have htot_mul : Nat.totient (e * r) = Nat.totient e * Nat.totient r :=
      Nat.totient_mul hr.2.symm
    have he_ne : (e : ℝ) ≠ 0 := by exact_mod_cast he_pos.ne'
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have hte_ne : (Nat.totient e : ℝ) ≠ 0 := (totient_pos_of_pos he_pos).ne'
    have htr_ne : (Nat.totient r : ℝ) ≠ 0 := (totient_pos_of_pos hr_pos).ne'
    have hV_ne : selV z ≠ 0 := (selV_pos hz).ne'
    simp only [hmu_mul, htot_mul, Int.cast_mul, Nat.cast_mul]
    field_simp
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  suffices hsum1 : ∑ r ∈ A, (ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ) * selS z (e * r) = 1 by
    rw [hsum1, mul_one]
  -- Expand selS z (e * r) and reindex via t = r * m in A
  have hexpand : ∑ r ∈ A, (ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ) * selS z (e * r) =
      ∑ r ∈ A, ∑ m ∈ (sqf (z / (e * r))).filter (fun m => Nat.Coprime m (e * r)),
        (ArithmeticFunction.moebius r : ℝ) / (Nat.totient (r * m) : ℝ) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    unfold selS
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_filter] at hm
    have hcop_rm : Nat.Coprime r m := (hm.2.coprime_dvd_right (dvd_mul_left r e)).symm
    rw [Nat.totient_mul hcop_rm, Nat.cast_mul]
    ring
  rw [hexpand]
  let P := A.sigma fun r => (sqf (z / (e * r))).filter (fun m => Nat.Coprime m (e * r))
  let Q := A.sigma fun t => t.divisors
  have hP_eq : (∑ r ∈ A, ∑ m ∈ (sqf (z / (e * r))).filter (fun m => Nat.Coprime m (e * r)),
      (ArithmeticFunction.moebius r : ℝ) / (Nat.totient (r * m) : ℝ)) =
      ∑ x ∈ P, (ArithmeticFunction.moebius x.1 : ℝ) / (Nat.totient (x.1 * x.2) : ℝ) :=
    (Finset.sum_sigma A (fun r => (sqf (z / (e * r))).filter (fun m => Nat.Coprime m (e * r)))
      (fun x => (ArithmeticFunction.moebius x.1 : ℝ) / (Nat.totient (x.1 * x.2) : ℝ))).symm
  rw [hP_eq]
  have hsigma : ∑ x ∈ P, (ArithmeticFunction.moebius x.1 : ℝ) / (Nat.totient (x.1 * x.2) : ℝ) =
      ∑ y ∈ Q, (ArithmeticFunction.moebius y.2 : ℝ) / (Nat.totient y.1 : ℝ) := by
    refine Finset.sum_bij (fun x _ => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [P, Finset.mem_sigma, A, Finset.mem_filter] at hx
      rcases hx with ⟨⟨hr_sqf, hr_cop⟩, ⟨hm_sqf, hm_cop⟩⟩
      have hr_pos : 0 < x.1 := pos_of_mem_sqf hr_sqf
      have hm_pos : 0 < x.2 := pos_of_mem_sqf hm_sqf
      have hm_le : x.2 ≤ z / (e * x.1) := le_of_mem_sqf hm_sqf
      have hr_sq : Squarefree x.1 := squarefree_of_mem_sqf hr_sqf
      have hm_sq : Squarefree x.2 := squarefree_of_mem_sqf hm_sqf
      have hcop_rm : Nat.Coprime x.1 x.2 := (hm_cop.coprime_dvd_right (dvd_mul_left x.1 e)).symm
      have hcop_me : Nat.Coprime x.2 e := hm_cop.coprime_dvd_right (dvd_mul_right e x.1)
      have hle_ze : x.1 * x.2 ≤ z / e := by
        rw [← Nat.div_div_eq_div_mul] at hm_le
        calc x.1 * x.2 ≤ x.1 * ((z / e) / x.1) := Nat.mul_le_mul_left x.1 hm_le
          _ ≤ z / e := Nat.mul_div_le (z / e) x.1
      simp only [Q, Finset.mem_sigma, A, Finset.mem_filter, sqf, Finset.mem_Icc]
      refine ⟨⟨⟨⟨Nat.mul_pos hr_pos hm_pos, hle_ze⟩,
        (Nat.squarefree_mul hcop_rm).mpr ⟨hr_sq, hm_sq⟩⟩,
        hr_cop.mul_left hcop_me⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right x.1 x.2, (Nat.mul_pos hr_pos hm_pos).ne'⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁.1 * x₁.2 = x₂.1 * x₂.2 := congrArg Sigma.fst heq
      have h2 : x₁.1 = x₂.1 := by
        have := congrArg Sigma.snd heq
        simpa using this
      simp only [P, Finset.mem_sigma, A, Finset.mem_filter] at hx₁
      have hr_pos : 0 < x₁.1 := pos_of_mem_sqf hx₁.1.1
      have h3 : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left hr_pos (h2 ▸ h1)
      cases x₁; cases x₂
      simp only at h2 h3
      subst h2; subst h3; rfl
    · intro y hy
      simp only [Q, Finset.mem_sigma, A, Finset.mem_filter] at hy
      rcases hy with ⟨⟨ht_sqf, ht_cop⟩, hr_div⟩
      have ht_pos : 0 < y.1 := pos_of_mem_sqf ht_sqf
      have ht_le : y.1 ≤ z / e := le_of_mem_sqf ht_sqf
      have ht_sq : Squarefree y.1 := squarefree_of_mem_sqf ht_sqf
      have hrd : y.2 ∣ y.1 := Nat.dvd_of_mem_divisors hr_div
      have hr_pos : 0 < y.2 := Nat.pos_of_dvd_of_pos hrd ht_pos
      have hm_pos : 0 < y.1 / y.2 := Nat.div_pos (Nat.le_of_dvd ht_pos hrd) hr_pos
      have hcop_rm : Nat.Coprime y.2 (y.1 / y.2) := coprime_div_of_squarefree ht_sq hrd
      have hcop_re : Nat.Coprime y.2 e := ht_cop.coprime_dvd_left hrd
      have hcop_me : Nat.Coprime (y.1 / y.2) e :=
        ht_cop.coprime_dvd_left (Nat.div_dvd_of_dvd hrd)
      refine ⟨⟨y.2, y.1 / y.2⟩, ?_, ?_⟩
      · simp only [P, Finset.mem_sigma, A, Finset.mem_filter, sqf, Finset.mem_Icc]
        refine ⟨⟨⟨⟨hr_pos, (Nat.le_of_dvd ht_pos hrd).trans ht_le⟩,
          ht_sq.squarefree_of_dvd hrd⟩, hcop_re⟩,
          ⟨⟨⟨hm_pos, ?_⟩, ht_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hrd)⟩,
          hcop_me.mul_right hcop_rm.symm⟩⟩
        rw [← Nat.div_div_eq_div_mul]
        exact (Nat.le_div_iff_mul_le hr_pos).mpr (by rw [mul_comm, Nat.mul_div_cancel' hrd]; exact ht_le)
      · exact Sigma.ext (Nat.mul_div_cancel' hrd) (heq_of_eq rfl)
    · intro _ _; rfl
  rw [hsigma, Finset.sum_sigma A (fun t => t.divisors)
    (fun y => (ArithmeticFunction.moebius y.2 : ℝ) / (Nat.totient y.1 : ℝ))]
  have hinner : ∀ t ∈ A,
      ∑ r ∈ t.divisors, (ArithmeticFunction.moebius r : ℝ) / (Nat.totient t : ℝ) =
        if t = 1 then (1 : ℝ) else 0 := by
    intro t _
    rw [← Finset.sum_div, sum_moebius_divisors_real]
    split_ifs with ht
    · subst ht; simp
    · simp
  rw [Finset.sum_congr rfl hinner]
  have h1A : 1 ∈ A := by
    simp only [A, Finset.mem_filter]
    exact ⟨one_mem_sqf (Nat.div_pos he_le he_pos), Nat.coprime_one_left e⟩
  rw [Finset.sum_ite_eq' A 1 (fun _ => (1 : ℝ)), if_pos h1A]

private lemma selberg_quadratic_form {z : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ sqf z, ∑ d₂ ∈ sqf z,
      selLam z d₁ * selLam z d₂ / (Nat.lcm d₁ d₂ : ℝ) = 1 / selV z := by
  have hlcm : ∀ d₁ ∈ sqf z, ∀ d₂ ∈ sqf z,
      selLam z d₁ * selLam z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ e ∈ sqf z, if e ∣ d₁ ∧ e ∣ d₂ then
          (Nat.totient e : ℝ) * (selLam z d₁ / (d₁ : ℝ)) * (selLam z d₂ / (d₂ : ℝ)) else 0 := by
    intro d₁ hd₁ d₂ hd₂
    have h1_pos : 0 < d₁ := pos_of_mem_sqf hd₁
    have h2_pos : 0 < d₂ := pos_of_mem_sqf hd₂
    have h1_sq : Squarefree d₁ := squarefree_of_mem_sqf hd₁
    have h1_le : d₁ ≤ z := le_of_mem_sqf hd₁
    have hmul : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
    have hlcm_ne : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.lcm_ne_zero h1_pos.ne' h2_pos.ne')
    have hd1_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast h1_pos.ne'
    have hd2_ne : (d₂ : ℝ) ≠ 0 := by exact_mod_cast h2_pos.ne'
    have hdiv : (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) = (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
      field_simp
      linarith
    have hgcd_sum : (Nat.gcd d₁ d₂ : ℝ) =
        ∑ e ∈ sqf z, if e ∣ d₁ ∧ e ∣ d₂ then (Nat.totient e : ℝ) else 0 := by
      rw [← Nat.sum_totient (Nat.gcd d₁ d₂), Nat.cast_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [Nat.mem_divisors, Finset.mem_filter, sqf, Finset.mem_Icc]
      constructor
      · rintro ⟨heg, hne⟩
        have he1 : e ∣ d₁ := dvd_trans heg (Nat.gcd_dvd_left d₁ d₂)
        have he2 : e ∣ d₂ := dvd_trans heg (Nat.gcd_dvd_right d₁ d₂)
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos he1 h1_pos, (Nat.le_of_dvd h1_pos he1).trans h1_le⟩,
          h1_sq.squarefree_of_dvd he1⟩, he1, he2⟩
      · rintro ⟨_, he1, he2⟩
        exact ⟨Nat.dvd_gcd he1 he2, (Nat.gcd_pos_of_pos_left d₂ h1_pos).ne'⟩
    calc
      selLam z d₁ * selLam z d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = selLam z d₁ * selLam z d₂ * ((1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by ring
      _ = (Nat.gcd d₁ d₂ : ℝ) * ((selLam z d₁ / (d₁ : ℝ)) * (selLam z d₂ / (d₂ : ℝ))) := by
          rw [hdiv]; ring
      _ = ∑ e ∈ sqf z,
            (if e ∣ d₁ ∧ e ∣ d₂ then (Nat.totient e : ℝ) else 0) *
              ((selLam z d₁ / (d₁ : ℝ)) * (selLam z d₂ / (d₂ : ℝ))) := by
          rw [hgcd_sum, Finset.sum_mul]
      _ = ∑ e ∈ sqf z, if e ∣ d₁ ∧ e ∣ d₂ then
            (Nat.totient e : ℝ) * (selLam z d₁ / (d₁ : ℝ)) * (selLam z d₂ / (d₂ : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
  have hswap :
      ∑ d₁ ∈ sqf z, ∑ d₂ ∈ sqf z, selLam z d₁ * selLam z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ e ∈ sqf z, (Nat.totient e : ℝ) *
          (∑ d ∈ (sqf z).filter (e ∣ ·), selLam z d / (d : ℝ)) ^ 2 := by
    calc
      ∑ d₁ ∈ sqf z, ∑ d₂ ∈ sqf z, selLam z d₁ * selLam z d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = ∑ d₁ ∈ sqf z, ∑ d₂ ∈ sqf z, ∑ e ∈ sqf z,
            if e ∣ d₁ ∧ e ∣ d₂ then
              (Nat.totient e : ℝ) * (selLam z d₁ / (d₁ : ℝ)) * (selLam z d₂ / (d₂ : ℝ))
            else 0 := by
          refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ =>
            hlcm d₁ hd₁ d₂ hd₂
      _ = ∑ d₁ ∈ sqf z, ∑ e ∈ sqf z, ∑ d₂ ∈ sqf z,
            if e ∣ d₁ ∧ e ∣ d₂ then
              (Nat.totient e : ℝ) * (selLam z d₁ / (d₁ : ℝ)) * (selLam z d₂ / (d₂ : ℝ))
            else 0 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e ∈ sqf z, ∑ d₁ ∈ sqf z, ∑ d₂ ∈ sqf z,
            if e ∣ d₁ ∧ e ∣ d₂ then
              (Nat.totient e : ℝ) * (selLam z d₁ / (d₁ : ℝ)) * (selLam z d₂ / (d₂ : ℝ))
            else 0 := Finset.sum_comm
      _ = ∑ e ∈ sqf z, (Nat.totient e : ℝ) *
            (∑ d ∈ (sqf z).filter (e ∣ ·), selLam z d / (d : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          by_cases h1 : e ∣ d₁
          · rw [if_pos h1, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₂ _ => ?_
            by_cases h2 : e ∣ d₂
            · simp [h1, h2, mul_assoc]
            · simp [h1, h2]
          · simp [h1]
  rw [hswap]
  have hterm : ∀ e ∈ sqf z,
      (Nat.totient e : ℝ) * (∑ d ∈ (sqf z).filter (e ∣ ·), selLam z d / (d : ℝ)) ^ 2 =
        ((1 : ℝ) / (Nat.totient e : ℝ)) / (selV z) ^ 2 := by
    intro e he
    rw [selberg_inner_sum hz he]
    have he_sq : Squarefree e := squarefree_of_mem_sqf he
    have hmu_sq : (ArithmeticFunction.moebius e : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree he_sq]
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hte_ne : (Nat.totient e : ℝ) ≠ 0 := (totient_pos_of_pos (pos_of_mem_sqf he)).ne'
    have hV_ne : selV z ≠ 0 := (selV_pos hz).ne'
    rw [div_pow, hmu_sq, mul_pow]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  change selV z / (selV z) ^ 2 = 1 / selV z
  have hV_ne : selV z ≠ 0 := (selV_pos hz).ne'
  field_simp

private lemma card_multiples_Ioc (M H L : ℕ) (hL : 1 ≤ L) :
    ((Finset.Ioc M (M + H)).filter (L ∣ ·)).card = (M + H) / L - M / L := by
  have hbij : ((Finset.Ioc M (M + H)).filter (L ∣ ·)).card =
      (Finset.Ioc (M / L) ((M + H) / L)).card := by
    refine Finset.card_bij (fun n _ => n / L) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
      constructor
      · by_contra hle
        have h1 : n / L ≤ M / L := by omega
        have h2 := Nat.mul_le_mul_left L h1
        rw [Nat.mul_div_cancel' hn.2] at h2
        have h3 := Nat.mul_div_le M L
        omega
      · exact Nat.div_le_div_right hn.1.2
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter] at hn₁ hn₂
      rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
    · intro k hk
      simp only [Finset.mem_Ioc] at hk
      refine ⟨L * k, ?_, Nat.mul_div_cancel_left k (by omega)⟩
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right L k⟩
      · have h1 : M / L + 1 ≤ k := by omega
        have h2 : M < L * (M / L + 1) := by
          have := Nat.div_add_mod M L
          have := Nat.mod_lt M (by omega : 0 < L)
          nlinarith
        have h3 := Nat.mul_le_mul_left L h1
        omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mp hk.2 |> fun h => by linarith
  rw [hbij, Nat.card_Ioc]

private lemma abs_card_multiples_sub_div_le_one (M H L : ℕ) (hL : 1 ≤ L) :
    |(((Finset.Ioc M (M + H)).filter (L ∣ ·)).card : ℝ) - (H : ℝ) / (L : ℝ)| ≤ 1 := by
  rw [card_multiples_Ioc M H L hL]
  have hle_div : M / L ≤ (M + H) / L := Nat.div_le_div_right (Nat.le_add_right M H)
  rw [Nat.cast_sub hle_div]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h1 : ((M + H) / L : ℕ) * L ≤ M + H := Nat.div_mul_le_self (M + H) L
  have h2 : M + H < ((M + H) / L + 1) * L := by
    have := Nat.div_add_mod (M + H) L
    have := Nat.mod_lt (M + H) (by omega : 0 < L)
    nlinarith
  have h3 : (M / L : ℕ) * L ≤ M := Nat.div_mul_le_self M L
  have h4 : M < (M / L + 1) * L := by
    have := Nat.div_add_mod M L
    have := Nat.mod_lt M (by omega : 0 < L)
    nlinarith
  have h1R : (((M + H) / L : ℕ) : ℝ) * (L : ℝ) ≤ (M : ℝ) + (H : ℝ) := by exact_mod_cast h1
  have h2R : (M : ℝ) + (H : ℝ) < ((((M + H) / L : ℕ) : ℝ) + 1) * (L : ℝ) := by exact_mod_cast h2
  have h3R : ((M / L : ℕ) : ℝ) * (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast h3
  have h4R : (M : ℝ) < (((M / L : ℕ) : ℝ) + 1) * (L : ℝ) := by exact_mod_cast h4
  rw [abs_le]
  constructor
  · rw [← mul_le_mul_iff_of_pos_right hL_pos]
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hL_pos.ne']
    linarith
  · rw [← mul_le_mul_iff_of_pos_right hL_pos]
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hL_pos.ne']
    linarith

private lemma selberg_prime_bound (M H z : ℕ) (hz : 1 ≤ z) :
    (((Finset.Ioc M (M + H)).filter Nat.Prime).card : ℝ) ≤
      (z : ℝ) + (H : ℝ) / Real.log ((z : ℝ) + 1) + (z : ℝ) ^ 2 := by
  let I := Finset.Ioc M (M + H)
  let P := I.filter Nat.Prime
  have hsplit : P.card ≤ z + (P.filter (fun p => z < p)).card := by
    have hunion : P = P.filter (fun p => p ≤ z) ∪ P.filter (fun p => z < p) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        by_cases h : p ≤ z
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hle1 : P.card ≤ (P.filter (fun p => p ≤ z)).card + (P.filter (fun p => z < p)).card := by
      conv_lhs => rw [hunion]
      exact Finset.card_union_le _ _
    have hsub : P.filter (fun p => p ≤ z) ⊆ Finset.Icc 1 z := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, P] at hp ⊢
      exact ⟨hp.1.2.one_le, hp.2⟩
    have hle2 : (P.filter (fun p => p ≤ z)).card ≤ z := by
      calc (P.filter (fun p => p ≤ z)).card ≤ (Finset.Icc 1 z).card := Finset.card_le_card hsub
        _ = z := by simp
    omega
  have hgt_bound : ((P.filter (fun p => z < p)).card : ℝ) ≤
      ∑ n ∈ I, (∑ d ∈ (sqf z).filter (· ∣ n), selLam z d) ^ 2 := by
    have hsub : P.filter (fun p => z < p) ⊆ I :=
      fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have h1 : ((P.filter (fun p => z < p)).card : ℝ) =
        ∑ p ∈ P.filter (fun p => z < p), (∑ d ∈ (sqf z).filter (· ∣ p), selLam z d) ^ 2 := by
      rw [← nsmul_one, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, P] at hp
      have hfilt : (sqf z).filter (· ∣ p) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hd_sqf, hdp⟩
          rcases hp.1.2.eq_one_or_self_of_dvd d hdp with rfl | rfl
          · rfl
          · have := le_of_mem_sqf hd_sqf
            omega
        · rintro rfl
          exact ⟨one_mem_sqf hz, one_dvd p⟩
      rw [hfilt, Finset.sum_singleton, selLam_one hz, one_pow]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hexpand : ∑ n ∈ I, (∑ d ∈ (sqf z).filter (· ∣ n), selLam z d) ^ 2 =
      ∑ d₁ ∈ sqf z, ∑ d₂ ∈ sqf z,
        selLam z d₁ * selLam z d₂ * ((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
    have hinner : ∀ n ∈ I, (∑ d ∈ (sqf z).filter (· ∣ n), selLam z d) ^ 2 =
        ∑ d₁ ∈ sqf z, ∑ d₂ ∈ sqf z,
          if Nat.lcm d₁ d₂ ∣ n then selLam z d₁ * selLam z d₂ else 0 := by
      intro n _
      rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases h1 : d₁ ∣ n
      · rw [if_pos h1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : d₂ ∣ n
        · rw [if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
        · rw [if_neg h2, if_neg (fun h => h2 ((Nat.lcm_dvd_iff.mp h).2))]
      · rw [if_neg h1]
        symm
        refine Finset.sum_eq_zero fun d₂ _ => ?_
        rw [if_neg (fun h => h1 ((Nat.lcm_dvd_iff.mp h).1))]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain : ∑ d₁ ∈ sqf z, ∑ d₂ ∈ sqf z,
      selLam z d₁ * selLam z d₂ * ((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) ≤
      (H : ℝ) / selV z + (z : ℝ) ^ 2 := by
    have hsplit2 : ∑ d₁ ∈ sqf z, ∑ d₂ ∈ sqf z,
        selLam z d₁ * selLam z d₂ * ((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) =
        (H : ℝ) * (∑ d₁ ∈ sqf z, ∑ d₂ ∈ sqf z, selLam z d₁ * selLam z d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
        ∑ d₁ ∈ sqf z, ∑ d₂ ∈ sqf z,
          selLam z d₁ * selLam z d₂ *
            (((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) - (H : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      ring
    rw [hsplit2, selberg_quadratic_form hz, mul_one_div]
    have herr : ∑ d₁ ∈ sqf z, ∑ d₂ ∈ sqf z,
        selLam z d₁ * selLam z d₂ *
          (((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) - (H : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) ≤
        (z : ℝ) ^ 2 := by
      have hterm : ∀ d₁ ∈ sqf z, ∀ d₂ ∈ sqf z,
          selLam z d₁ * selLam z d₂ *
            (((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) - (H : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) ≤ 1 := by
        intro d₁ hd₁ d₂ hd₂
        have hL : 1 ≤ Nat.lcm d₁ d₂ :=
          Nat.pos_of_ne_zero (Nat.lcm_ne_zero (pos_of_mem_sqf hd₁).ne' (pos_of_mem_sqf hd₂).ne')
        calc
          selLam z d₁ * selLam z d₂ *
              (((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) - (H : ℝ) / (Nat.lcm d₁ d₂ : ℝ))
            ≤ |selLam z d₁ * selLam z d₂ *
              (((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) - (H : ℝ) / (Nat.lcm d₁ d₂ : ℝ))| :=
              le_abs_self _
          _ = |selLam z d₁| * |selLam z d₂| *
              |(((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) - (H : ℝ) / (Nat.lcm d₁ d₂ : ℝ))| := by
              rw [abs_mul, abs_mul]
          _ ≤ 1 * 1 * 1 := by
              refine mul_le_mul (mul_le_mul (abs_selLam_le_one z d₁ hz) (abs_selLam_le_one z d₂ hz)
                (abs_nonneg _) zero_le_one)
                (abs_card_multiples_sub_div_le_one M H (Nat.lcm d₁ d₂) hL)
                (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      have hcard_sqf : ((sqf z).card : ℝ) ≤ (z : ℝ) := by
        have hsub : sqf z ⊆ Finset.Icc 1 z := Finset.filter_subset _ _
        have : (sqf z).card ≤ z := (Finset.card_le_card hsub).trans (by simp)
        exact_mod_cast this
      calc
        ∑ d₁ ∈ sqf z, ∑ d₂ ∈ sqf z,
            selLam z d₁ * selLam z d₂ *
              (((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) - (H : ℝ) / (Nat.lcm d₁ d₂ : ℝ))
          ≤ ∑ _d₁ ∈ sqf z, ∑ _d₂ ∈ sqf z, (1 : ℝ) :=
            Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
        _ = ((sqf z).card : ℝ) ^ 2 := by simp [sq]
        _ ≤ (z : ℝ) ^ 2 := by nlinarith
    linarith
  have hlog_pos : 0 < Real.log ((z : ℝ) + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hV_bound : (H : ℝ) / selV z ≤ (H : ℝ) / Real.log ((z : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by positivity) hlog_pos (log_add_one_le_selV z)
  have hsplitR : (P.card : ℝ) ≤ (z : ℝ) + ((P.filter (fun p => z < p)).card : ℝ) := by
    exact_mod_cast hsplit
  linarith

private lemma brun_titchmarsh_weak (M H : ℕ) (hH : 2 ≤ H) :
    (((Finset.Ioc M (M + H)).filter Nat.Prime).card : ℝ) ≤ 8 * (H : ℝ) / Real.log (H : ℝ) := by
  have hH_gt1 : (1 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 1 < H)
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos hH_gt1
  by_cases h16 : H < 16
  · have hcard : (((Finset.Ioc M (M + H)).filter Nat.Prime).card : ℝ) ≤ (H : ℝ) := by
      have h1 : ((Finset.Ioc M (M + H)).filter Nat.Prime).card ≤ (Finset.Ioc M (M + H)).card :=
        Finset.card_filter_le _ _
      rw [Nat.card_Ioc] at h1
      have h2 : M + H - M = H := by omega
      rw [h2] at h1
      exact_mod_cast h1
    have hlogH_le : Real.log (H : ℝ) ≤ 8 := by
      have hle16 : (H : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by
        norm_num
        exact_mod_cast (by omega : H ≤ 16)
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      calc Real.log (H : ℝ) ≤ Real.log ((2 : ℝ) ^ (4 : ℕ)) :=
            Real.log_le_log (by positivity) hle16
        _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 8 := by linarith
    have hH_le : (H : ℝ) ≤ 8 * (H : ℝ) / Real.log (H : ℝ) := by
      rw [le_div_iff₀ hlogH_pos]
      nlinarith
    exact hcard.trans hH_le
  · push Not at h16
    let z := Nat.sqrt (Nat.sqrt H)
    have hsqH : 4 ≤ Nat.sqrt H := by
      rw [Nat.le_sqrt]
      omega
    have hz2 : 2 ≤ z := by
      rw [Nat.le_sqrt]
      omega
    have hz1 : 1 ≤ z := by omega
    have hz_sq_le : z ^ 2 ≤ Nat.sqrt H := by
      simpa [sq] using Nat.sqrt_le (Nat.sqrt H)
    have hz4_le : z ^ 4 ≤ H := by
      calc z ^ 4 = (z ^ 2) ^ 2 := by ring
        _ ≤ (Nat.sqrt H) ^ 2 := Nat.pow_le_pow_left hz_sq_le 2
        _ ≤ H := by simpa [sq] using Nat.sqrt_le H
    have hH_lt : H < (z + 1) ^ 4 := by
      have h1 : Nat.sqrt H < (z + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt H)
      have h2 : Nat.sqrt H + 1 ≤ (z + 1) ^ 2 := by omega
      have h3 : H < (Nat.sqrt H + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt H
      calc H < (Nat.sqrt H + 1) ^ 2 := h3
        _ ≤ ((z + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = (z + 1) ^ 4 := by ring
    have hlog_comp : Real.log (H : ℝ) ≤ 4 * Real.log ((z : ℝ) + 1) := by
      have hH_ltR : (H : ℝ) ≤ ((z : ℝ) + 1) ^ (4 : ℕ) := by
        exact_mod_cast hH_lt.le
      calc Real.log (H : ℝ) ≤ Real.log (((z : ℝ) + 1) ^ (4 : ℕ)) :=
            Real.log_le_log (by positivity) hH_ltR
        _ = 4 * Real.log ((z : ℝ) + 1) := by rw [Real.log_pow]; norm_num
    have hlogz_pos : 0 < Real.log ((z : ℝ) + 1) := by
      apply Real.log_pos
      have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
      linarith
    have hmain_term : (H : ℝ) / Real.log ((z : ℝ) + 1) ≤ 4 * (H : ℝ) / Real.log (H : ℝ) := by
      rw [div_le_div_iff₀ hlogz_pos hlogH_pos]
      nlinarith
    have hsqrt_le : Real.log (H : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
      have hsq : Real.sqrt (H : ℝ) ^ 2 = (H : ℝ) := Real.sq_sqrt (by positivity)
      have hpos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr (by positivity)
      calc Real.log (H : ℝ) = Real.log (Real.sqrt (H : ℝ) ^ (2 : ℕ)) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (H : ℝ)) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (Real.sqrt (H : ℝ) - 1) := by linarith [Real.log_le_sub_one_of_pos hpos]
        _ ≤ 2 * Real.sqrt (H : ℝ) := by linarith
    have hz_sq_sqrt : (z : ℝ) ^ 2 ≤ Real.sqrt (H : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have : ((z : ℝ) ^ 2) ^ 2 = (z : ℝ) ^ 4 := by ring
      rw [this]
      exact_mod_cast hz4_le
    have herr_term : (z : ℝ) + (z : ℝ) ^ 2 ≤ 4 * (H : ℝ) / Real.log (H : ℝ) := by
      have hz_le_sq : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
        nlinarith
      have hsum : (z : ℝ) + (z : ℝ) ^ 2 ≤ 2 * Real.sqrt (H : ℝ) := by linarith
      rw [le_div_iff₀ hlogH_pos]
      have hsqH : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      calc ((z : ℝ) + (z : ℝ) ^ 2) * Real.log (H : ℝ)
        ≤ (2 * Real.sqrt (H : ℝ)) * (2 * Real.sqrt (H : ℝ)) :=
          mul_le_mul hsum hsqrt_le hlogH_pos.le (by positivity)
        _ = 4 * (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) := by ring
        _ = 4 * (H : ℝ) := by rw [hsqH]
    have hsb := selberg_prime_bound M H z hz1
    have h44 : 4 * (H : ℝ) / Real.log (H : ℝ) + 4 * (H : ℝ) / Real.log (H : ℝ) =
        8 * (H : ℝ) / Real.log (H : ℝ) := by ring
    linarith

private lemma bucket_weight_sum_le (j : ℕ) (hj : 2 ≤ j) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ ⌊2 * Real.sqrt (q : ℝ)⌋₊ = j) :
    ∑ q ∈ S, Real.log (q : ℝ) / Real.sqrt (q : ℝ) ≤ 64 := by
  let M := j ^ 2 / 4 - 1
  let H := j + 2
  have hS_sub : S ⊆ (Finset.Ioc M (M + H)).filter Nat.Prime := by
    intro q hq
    obtain ⟨hqp, hfl⟩ := hS q hq
    have hnonneg : 0 ≤ 2 * Real.sqrt (q : ℝ) := by positivity
    have hlo : (j : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
      rw [← hfl]; exact Nat.floor_le hnonneg
    have hhi : 2 * Real.sqrt (q : ℝ) < (j : ℝ) + 1 := by
      rw [← hfl]; exact Nat.lt_floor_add_one _
    have hsq_lo : (j : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by
      have : (2 * Real.sqrt (q : ℝ)) ^ 2 = 4 * (q : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      nlinarith
    have hsq_hi : 4 * (q : ℝ) < ((j : ℝ) + 1) ^ 2 := by
      have : (2 * Real.sqrt (q : ℝ)) ^ 2 = 4 * (q : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      nlinarith
    have hj2_le : j ^ 2 ≤ 4 * q := by exact_mod_cast hsq_lo
    have h4q_lt : 4 * q < (j + 1) ^ 2 := by exact_mod_cast hsq_hi
    have hdiv_ge : 1 ≤ j ^ 2 / 4 := by
      have : 4 ≤ j ^ 2 := by nlinarith
      omega
    have hM_lt : M < q := by
      have : j ^ 2 / 4 ≤ q := by omega
      omega
    have hq_le : q ≤ M + H := by
      have h4M : 4 * (j ^ 2 / 4) + 3 ≥ j ^ 2 := by omega
      have hMH : 4 * (M + H) = 4 * (j ^ 2 / 4) + 4 * j + 4 := by
        dsimp [M, H]
        omega
      have h4MH : 4 * (M + H) ≥ (j + 1) ^ 2 := by nlinarith
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hM_lt, hq_le⟩, hqp⟩
  have hterm : ∀ q ∈ S, Real.log (q : ℝ) / Real.sqrt (q : ℝ) ≤
      4 * Real.log ((j : ℝ) + 1) / (j : ℝ) := by
    intro q hq
    obtain ⟨hqp, hfl⟩ := hS q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
    have hsq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hlo : (j : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
      rw [← hfl]; exact Nat.floor_le (by positivity)
    have hhi : 2 * Real.sqrt (q : ℝ) < (j : ℝ) + 1 := by
      rw [← hfl]; exact Nat.lt_floor_add_one _
    have hq_lt : (q : ℝ) ≤ ((j : ℝ) + 1) ^ (2 : ℕ) := by
      have : (2 * Real.sqrt (q : ℝ)) ^ 2 = 4 * (q : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      nlinarith
    have hlog_le : Real.log (q : ℝ) ≤ 2 * Real.log ((j : ℝ) + 1) := by
      calc Real.log (q : ℝ) ≤ Real.log (((j : ℝ) + 1) ^ (2 : ℕ)) :=
            Real.log_le_log hq_pos hq_lt
        _ = 2 * Real.log ((j : ℝ) + 1) := by rw [Real.log_pow]; norm_num
    have hlog_nonneg : 0 ≤ Real.log (q : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast hqp.one_le
    rw [div_le_div_iff₀ hsq_pos hj_pos]
    nlinarith
  have hcard : (S.card : ℝ) ≤ 8 * ((j + 2 : ℕ) : ℝ) / Real.log ((j + 2 : ℕ) : ℝ) := by
    calc (S.card : ℝ) ≤ (((Finset.Ioc M (M + H)).filter Nat.Prime).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hS_sub
      _ ≤ 8 * (H : ℝ) / Real.log (H : ℝ) := brun_titchmarsh_weak M H (by omega)
  have hlog2_pos : 0 < Real.log ((j + 2 : ℕ) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < j + 2)
  have hlog_mono : Real.log ((j : ℝ) + 1) ≤ Real.log ((j + 2 : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity)
    push_cast; linarith
  have hlog1_nonneg : 0 ≤ Real.log ((j : ℝ) + 1) := by
    apply Real.log_nonneg
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hratio : ((j + 2 : ℕ) : ℝ) / (j : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hj_pos]
    push_cast
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  calc
    ∑ q ∈ S, Real.log (q : ℝ) / Real.sqrt (q : ℝ)
      ≤ ∑ _q ∈ S, 4 * Real.log ((j : ℝ) + 1) / (j : ℝ) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (4 * Real.log ((j : ℝ) + 1) / (j : ℝ)) := by simp
    _ ≤ (8 * ((j + 2 : ℕ) : ℝ) / Real.log ((j + 2 : ℕ) : ℝ)) *
          (4 * Real.log ((j : ℝ) + 1) / (j : ℝ)) := by
        refine mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 32 * (((j + 2 : ℕ) : ℝ) / (j : ℝ)) * (Real.log ((j : ℝ) + 1) / Real.log ((j + 2 : ℕ) : ℝ)) := by
        ring
    _ ≤ 32 * 2 * 1 := by
        have hlr : Real.log ((j : ℝ) + 1) / Real.log ((j + 2 : ℕ) : ℝ) ≤ 1 :=
          (div_le_one hlog2_pos).mpr hlog_mono
        have hlr_nn : 0 ≤ Real.log ((j : ℝ) + 1) / Real.log ((j + 2 : ℕ) : ℝ) :=
          div_nonneg hlog1_nonneg hlog2_pos.le
        have h1 : 32 * (((j + 2 : ℕ) : ℝ) / (j : ℝ)) ≤ 32 * 2 := by linarith
        exact mul_le_mul h1 hlr hlr_nn (by norm_num)
    _ = 64 := by norm_num

private noncomputable def decay (d : ℕ) : ℝ :=
  if d ≤ 1 then 1 else 32 / ((d : ℝ) * ((d : ℝ) - 1))

private lemma decay_nonneg (d : ℕ) : 0 ≤ decay d := by
  unfold decay
  split_ifs with h
  · norm_num
  · have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    positivity

private lemma gaussian_decay_bound (x : ℝ) (d : ℕ) (hd : 2 ≤ d → (d : ℝ) - 1 ≤ |x|) :
    gaussianPDFReal 0 (2 * (2 * ((11 / 6 : ℝ≥0)))) x ≤ decay d := by
  let w : ℝ≥0 := 2 * (2 * (11 / 6 : ℝ≥0))
  have hw : (w : ℝ) = 22 / 3 := by
    dsimp [w]
    norm_num
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hden : 1 ≤ Real.sqrt (2 * Real.pi * (w : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    rw [hw]
    nlinarith
  have hinv_le : (Real.sqrt (2 * Real.pi * (w : ℝ)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hden
  have hpdf : gaussianPDFReal 0 w x ≤ Real.exp (-x ^ 2 / (2 * (w : ℝ))) := by
    unfold gaussianPDFReal
    simp only [sub_zero]
    calc (Real.sqrt (2 * Real.pi * (w : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (w : ℝ)))
      ≤ 1 * Real.exp (-x ^ 2 / (2 * (w : ℝ))) :=
        mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le
      _ = Real.exp (-x ^ 2 / (2 * (w : ℝ))) := one_mul _
  unfold decay
  split_ifs with hle1
  · refine hpdf.trans ?_
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)
  · have hd2 : 2 ≤ d := by omega
    have hx : (d : ℝ) - 1 ≤ |x| := hd hd2
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hsq : ((d : ℝ) - 1) ^ 2 ≤ x ^ 2 := by
      have habs : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith
    have hexp_ge : 1 + ((d : ℝ) - 1) ^ 2 / 16 ≤ Real.exp (x ^ 2 / (2 * (w : ℝ))) := by
      have h1 : ((d : ℝ) - 1) ^ 2 / 16 ≤ x ^ 2 / (2 * (w : ℝ)) := by
        have h44 : (2 : ℝ) * (22 / 3) = 44 / 3 := by norm_num
        rw [hw, h44]
        have h0 : 0 ≤ ((d : ℝ) - 1) ^ 2 := sq_nonneg _
        linarith
      have h2 : 1 + ((d : ℝ) - 1) ^ 2 / 16 ≤ Real.exp (((d : ℝ) - 1) ^ 2 / 16) := by
        linarith [Real.add_one_le_exp (((d : ℝ) - 1) ^ 2 / 16)]
      exact h2.trans (Real.exp_le_exp.mpr h1)
    have hpos_lhs : 0 < 1 + ((d : ℝ) - 1) ^ 2 / 16 := by positivity
    have hpdf2 : Real.exp (-x ^ 2 / (2 * (w : ℝ))) ≤ (1 + ((d : ℝ) - 1) ^ 2 / 16)⁻¹ := by
      rw [neg_div, Real.exp_neg]
      exact inv_anti₀ hpos_lhs hexp_ge
    have halg : (1 + ((d : ℝ) - 1) ^ 2 / 16)⁻¹ ≤ 32 / ((d : ℝ) * ((d : ℝ) - 1)) := by
      have hd_pos : 0 < (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
      rw [inv_eq_one_div, div_le_div_iff₀ hpos_lhs hd_pos]
      nlinarith
    exact hpdf.trans (hpdf2.trans halg)

private lemma sum_decay_range_le (K : ℕ) :
    ∑ d ∈ Finset.range K, decay d ≤ 34 := by
  have htail : ∀ n : ℕ,
      ∑ d ∈ Finset.Ico 2 (n + 2), (32 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) =
        32 * (1 - 1 / ((n : ℝ) + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIco : Finset.Ico 2 (n + 1 + 2) = insert (n + 2) (Finset.Ico 2 (n + 2)) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.sum_insert (by simp), ih]
      push_cast
      have hsub : (n : ℝ) + 2 - 1 = (n : ℝ) + 1 := by ring
      rw [hsub]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
  by_cases hK : K ≤ 2
  · have hsub : Finset.range K ⊆ Finset.range 2 := Finset.range_mono hK
    calc ∑ d ∈ Finset.range K, decay d
      ≤ ∑ d ∈ Finset.range 2, decay d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => decay_nonneg d)
      _ = 2 := by simp [Finset.sum_range_succ, decay]; norm_num
      _ ≤ 34 := by norm_num
  · have hsplit : Finset.range K = Finset.range 2 ∪ Finset.Ico 2 K := by
      ext d
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 K) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [Finset.mem_range, Finset.mem_Ico] at hd1 hd2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead : ∑ d ∈ Finset.range 2, decay d = 2 := by
      simp [Finset.sum_range_succ, decay]; norm_num
    have htail_eq : ∑ d ∈ Finset.Ico 2 K, decay d =
        ∑ d ∈ Finset.Ico 2 ((K - 2) + 2), (32 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) := by
      have hKeq : (K - 2) + 2 = K := by omega
      rw [hKeq]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [Finset.mem_Ico] at hd
      unfold decay
      rw [if_neg (by omega)]
    rw [hhead, htail_eq, htail (K - 2)]
    have hpos : (0 : ℝ) ≤ 1 / (((K - 2 : ℕ) : ℝ) + 1) := by positivity
    linarith

private lemma sum_dist_decay_le (J c₀ : ℕ) :
    ∑ j ∈ Finset.range J, decay (Nat.dist j c₀) ≤ 68 := by
  have hsplit : Finset.range J =
      (Finset.range J).filter (· ≤ c₀) ∪ (Finset.range J).filter (fun j => c₀ < j) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      by_cases h : j ≤ c₀
      · exact Or.inl ⟨hj, h⟩
      · exact Or.inr ⟨hj, by omega⟩
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hdisj : Disjoint ((Finset.range J).filter (· ≤ c₀))
      ((Finset.range J).filter (fun j => c₀ < j)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hle_left : ∑ j ∈ (Finset.range J).filter (· ≤ c₀), decay (Nat.dist j c₀) ≤ 34 := by
    have hinj : Set.InjOn (fun j => Nat.dist j c₀) (((Finset.range J).filter (· ≤ c₀)) : Set ℕ) := by
      intro j₁ h1 j₂ h2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
      dsimp only at heq
      rw [Nat.dist_eq_sub_of_le h1.2, Nat.dist_eq_sub_of_le h2.2] at heq
      omega
    have hsub : ((Finset.range J).filter (· ≤ c₀)).image (fun j => Nat.dist j c₀) ⊆
        Finset.range (c₀ + 1) := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      simp only [Finset.mem_filter] at hj
      rw [Nat.dist_eq_sub_of_le hj.2, Finset.mem_range]
      omega
    rw [← Finset.sum_image (f := decay) hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => decay_nonneg d)).trans
      (sum_decay_range_le (c₀ + 1))
  have hle_right : ∑ j ∈ (Finset.range J).filter (fun j => c₀ < j), decay (Nat.dist j c₀) ≤ 34 := by
    have hinj : Set.InjOn (fun j => Nat.dist j c₀)
        (((Finset.range J).filter (fun j => c₀ < j)) : Set ℕ) := by
      intro j₁ h1 j₂ h2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
      dsimp only at heq
      rw [Nat.dist_eq_sub_of_le_right h1.2.le, Nat.dist_eq_sub_of_le_right h2.2.le] at heq
      omega
    have hsub : ((Finset.range J).filter (fun j => c₀ < j)).image (fun j => Nat.dist j c₀) ⊆
        Finset.range (J + 1) := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      rw [Nat.dist_eq_sub_of_le_right hj.2.le]
      omega
    rw [← Finset.sum_image (f := decay) hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => decay_nonneg d)).trans
      (sum_decay_range_le (J + 1))
  linarith

private lemma prime_gaussian_sum_le (c : ℝ) (hc : 0 ≤ c) :
    ∑ q ∈ (Finset.range (⌊c ^ 2⌋₊ + 1)).filter Nat.Prime,
      (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) *
        gaussianPDFReal 0 (2 * (2 * ((11 / 6 : ℝ≥0)))) (2 * Real.sqrt (q : ℝ) - c) ≤ 4352 := by
  let Q := (Finset.range (⌊c ^ 2⌋₊ + 1)).filter Nat.Prime
  let J := ⌊2 * Real.sqrt ((⌊c ^ 2⌋₊ + 1 : ℕ) : ℝ)⌋₊ + 1
  let c₀ := ⌊c⌋₊
  have hmaps : ∀ q ∈ Q, ⌊2 * Real.sqrt (q : ℝ)⌋₊ ∈ Finset.range J := by
    intro q hq
    simp only [Q, Finset.mem_filter, Finset.mem_range] at hq
    simp only [J, Finset.mem_range]
    have hmono : 2 * Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt ((⌊c ^ 2⌋₊ + 1 : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.sqrt_le_sqrt
      exact_mod_cast hq.1.le
    have := Nat.floor_mono hmono
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hbucket : ∀ j ∈ Finset.range J,
      ∑ q ∈ Q.filter (fun q : ℕ => ⌊2 * Real.sqrt (q : ℝ)⌋₊ = j),
        (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) *
          gaussianPDFReal 0 (2 * (2 * ((11 / 6 : ℝ≥0)))) (2 * Real.sqrt (q : ℝ) - c) ≤
        64 * decay (Nat.dist j c₀) := by
    intro j _
    set S := Q.filter (fun q : ℕ => ⌊2 * Real.sqrt (q : ℝ)⌋₊ = j)
    by_cases hEmpty : S = ∅
    · rw [hEmpty, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (decay_nonneg _)
    · obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hq₀_mem := Finset.mem_filter.mp hq₀
      have hq₀_p : q₀.Prime := (Finset.mem_filter.mp hq₀_mem.1).2
      have hj2 : 2 ≤ j := by
        rw [← hq₀_mem.2]
        rw [Nat.le_floor_iff (by positivity)]
        push_cast
        have h4 : (4 : ℝ) ≤ 4 * (q₀ : ℝ) := by
          have : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_p.two_le
          linarith
        have hsq : (2 * Real.sqrt (q₀ : ℝ)) ^ 2 = 4 * (q₀ : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        nlinarith [Real.sqrt_nonneg (q₀ : ℝ)]
      have hterm : ∀ q ∈ S,
          (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) *
            gaussianPDFReal 0 (2 * (2 * ((11 / 6 : ℝ≥0)))) (2 * Real.sqrt (q : ℝ) - c) ≤
            (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * decay (Nat.dist j c₀) := by
        intro q hq
        have hqm := Finset.mem_filter.mp hq
        have hqp : q.Prime := (Finset.mem_filter.mp hqm.1).2
        have hlog_nn : 0 ≤ Real.log (q : ℝ) / Real.sqrt (q : ℝ) := by
          apply div_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_le)) (Real.sqrt_nonneg _)
        refine mul_le_mul_of_nonneg_left ?_ hlog_nn
        apply gaussian_decay_bound
        intro hd2
        have hj_lo : (j : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
          rw [← hqm.2]; exact Nat.floor_le (by positivity)
        have hj_hi : 2 * Real.sqrt (q : ℝ) < (j : ℝ) + 1 := by
          rw [← hqm.2]; exact Nat.lt_floor_add_one _
        have hc_lo : (c₀ : ℝ) ≤ c := Nat.floor_le hc
        have hc_hi : c < (c₀ : ℝ) + 1 := Nat.lt_floor_add_one c
        by_cases hjc : j ≤ c₀
        · have hdist : Nat.dist j c₀ = c₀ - j := Nat.dist_eq_sub_of_le hjc
          have hdistR : (Nat.dist j c₀ : ℝ) = (c₀ : ℝ) - (j : ℝ) := by
            rw [hdist, Nat.cast_sub hjc]
          rw [hdistR, le_abs]
          right
          linarith
        · have hdist : Nat.dist j c₀ = j - c₀ := Nat.dist_eq_sub_of_le_right (by omega)
          have hdistR : (Nat.dist j c₀ : ℝ) = (j : ℝ) - (c₀ : ℝ) := by
            rw [hdist, Nat.cast_sub (by omega : c₀ ≤ j)]
          rw [hdistR, le_abs]
          left
          linarith
      calc
        ∑ q ∈ S, (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) *
            gaussianPDFReal 0 (2 * (2 * ((11 / 6 : ℝ≥0)))) (2 * Real.sqrt (q : ℝ) - c)
          ≤ ∑ q ∈ S, (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * decay (Nat.dist j c₀) :=
            Finset.sum_le_sum hterm
        _ = (∑ q ∈ S, Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * decay (Nat.dist j c₀) := by
            rw [← Finset.sum_mul]
        _ ≤ 64 * decay (Nat.dist j c₀) := by
            refine mul_le_mul_of_nonneg_right ?_ (decay_nonneg _)
            refine bucket_weight_sum_le j hj2 S fun q hq => ?_
            have hqm := Finset.mem_filter.mp hq
            exact ⟨(Finset.mem_filter.mp hqm.1).2, hqm.2⟩
  calc
    ∑ j ∈ Finset.range J, ∑ q ∈ Q.filter (fun q : ℕ => ⌊2 * Real.sqrt (q : ℝ)⌋₊ = j),
        (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) *
          gaussianPDFReal 0 (2 * (2 * ((11 / 6 : ℝ≥0)))) (2 * Real.sqrt (q : ℝ) - c)
      ≤ ∑ j ∈ Finset.range J, 64 * decay (Nat.dist j c₀) := Finset.sum_le_sum hbucket
    _ = 64 * ∑ j ∈ Finset.range J, decay (Nat.dist j c₀) := by rw [← Finset.mul_sum]
    _ ≤ 64 * 68 := mul_le_mul_of_nonneg_left (sum_dist_decay_le J c₀) (by norm_num)
    _ = 4352 := by norm_num

private lemma lintegral_sum_dirac (Q : Finset ℕ) (w : ℝ≥0) (a : ℕ → ℝ≥0) (y : ℕ → ℝ) :
    ∫⁻ x, gaussianPDF 0 w x ∂
      ((∑ q ∈ Q, (⟨(a q) • Measure.dirac (y q), inferInstance⟩ : FiniteMeasure ℝ) :
        FiniteMeasure ℝ) : Measure ℝ) =
      ∑ q ∈ Q, (a q : ℝ≥0∞) * gaussianPDF 0 w (y q) := by
  let μ : ℕ → FiniteMeasure ℝ := fun q => ⟨(a q) • Measure.dirac (y q), inferInstance⟩
  change ∫⁻ x, gaussianPDF 0 w x ∂((∑ q ∈ Q, μ q : FiniteMeasure ℝ) : Measure ℝ) = _
  rw [FiniteMeasure.toMeasure_sum, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun q _ => ?_
  change ∫⁻ x, gaussianPDF 0 w x ∂((a q) • Measure.dirac (y q)) = _
  rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_gaussianPDF _ _)]
  simp only [ENNReal.smul_def, smul_eq_mul]

end SelbergA046704

theorem OMA.solution : OMA.R_oeis_a046704_R1.H3 := by
  refine ⟨4352, fun n => ?_⟩
  let variance : ℝ≥0 := 11 / 6
  let coordinate (m : ℕ) : ℝ := 2 * Real.sqrt ((9 / 2 : ℝ) * Real.log m / Real.log 10)
  let c := coordinate n
  let Q := (Finset.range (⌊c ^ 2⌋₊ + 1)).filter Nat.Prime
  have hc : 0 ≤ c := by
    dsimp [c, coordinate]
    positivity
  have hlint := SelbergA046704.lintegral_sum_dirac Q (2 * (2 * variance))
    (fun q => Real.toNNReal (Real.log q / Real.sqrt q)) (fun q => 2 * Real.sqrt q - c)
  change ∫⁻ x, gaussianPDF 0 (2 * (2 * variance)) x ∂
    ((∑ q ∈ Q, (⟨(Real.toNNReal (Real.log q / Real.sqrt q)) •
      Measure.dirac (2 * Real.sqrt q - c), inferInstance⟩ : FiniteMeasure ℝ) :
      FiniteMeasure ℝ) : Measure ℝ) ≤ ((4352 : ℝ≥0) : ℝ≥0∞)
  rw [hlint]
  have hterm : ∀ q ∈ Q,
      ((Real.toNNReal (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) : ℝ≥0) : ℝ≥0∞) *
        gaussianPDF 0 (2 * (2 * variance)) (2 * Real.sqrt (q : ℝ) - c) =
      ENNReal.ofReal ((Real.log (q : ℝ) / Real.sqrt (q : ℝ)) *
        gaussianPDFReal 0 (2 * (2 * variance)) (2 * Real.sqrt (q : ℝ) - c)) := by
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hlog_nn : 0 ≤ Real.log (q : ℝ) / Real.sqrt (q : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_le)) (Real.sqrt_nonneg _)
    simp only [gaussianPDF]
    rw [ENNReal.ofReal_mul hlog_nn]
    rfl
  rw [Finset.sum_congr rfl hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · calc ENNReal.ofReal (∑ q ∈ Q, (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) *
            gaussianPDFReal 0 (2 * (2 * variance)) (2 * Real.sqrt (q : ℝ) - c))
      ≤ ENNReal.ofReal (4352 : ℝ) :=
        ENNReal.ofReal_le_ofReal (SelbergA046704.prime_gaussian_sum_le c hc)
      _ = ((4352 : ℝ≥0) : ℝ≥0∞) := by norm_num
  · intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    exact mul_nonneg
      (div_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_le)) (Real.sqrt_nonneg _))
      (gaussianPDFReal_nonneg _ _ _)
