import OMAStatements.S_oeis_a232239

/-!
Above the small exceptions, both twins have the same odd binary length.
The four primality tests also restrict the lower prime modulo 105. The two
hypotheses concern cofinal widths for the first three prime tests and extending
a width with such a witness to one satisfying both concatenation tests.
-/

namespace OMA.R_oeis_a232239_R1

open OMA.S_oeis_a232239 (T)

private theorem pow_period (k : ℕ) : 2 ^ (k % 12) ≡ 2 ^ k [MOD 105] := by
  have h : 1 ≡ (2 : ℕ) ^ 12 [MOD 105] := by decide
  calc
    2 ^ (k % 12) ≡ 2 ^ (k % 12) * (2 ^ 12) ^ (k / 12) [MOD 105] := by
      simpa only [one_pow, mul_one] using (h.pow (k / 12)).mul_left (2 ^ (k % 12))
    _ ≡ 2 ^ k [MOD 105] := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem prime_mod_ne_zero {p q : ℕ} (hp : p.Prime) (hq : 1 < q) (hlt : q < p) :
    p % q ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with he | he <;> omega

private theorem same_size {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (hl : 3 < p) :
    (p + 2).size = p.size := by
  apply le_antisymm _ (Nat.size_le_size (by omega))
  apply Nat.size_le.mpr
  by_contra! hcross
  let k := p.size
  have hk : 0 < k := Nat.size_pos.mpr (by omega)
  have hlt : p < 2 ^ k := Nat.lt_size_self p
  have heven : 2 ^ k % 2 = 0 := by
    have he : k = (k - 1) + 1 := by omega
    rw [he, pow_succ]
    omega
  have hodd : p % 2 ≠ 0 := prime_mod_ne_zero hp (by decide) (by omega)
  change 2 ^ k ≤ p + 2 at hcross
  have he : 2 ^ k = p + 1 := by omega
  let r : Fin 12 := ⟨k % 12, Nat.mod_lt _ (by decide)⟩
  have hpow := (pow_period k).of_dvd (by decide : 3 ∣ 105)
  have hcases : ∀ r : Fin 12, (2 ^ r.val) % 3 = 1 ∨ (2 ^ r.val) % 3 = 2 := by decide +kernel
  have h := hcases r
  change (2 ^ (k % 12)) % 3 = (2 ^ k) % 3 at hpow
  change (2 ^ (k % 12)) % 3 = 1 ∨ (2 ^ (k % 12)) % 3 = 2 at h
  rw [hpow, he] at h
  have h₁ := prime_mod_ne_zero hp (q := 3) (by decide) hl
  have h₂ := prime_mod_ne_zero hq (q := 3) (by decide) (by omega)
  omega

private def first (k p : ℕ) : ℕ := p * 2 ^ k + (p + 2)

private def reverse (k p : ℕ) : ℕ := (p + 2) * 2 ^ k + p

private def admissible (k p : ℕ) : Prop :=
  if k % 3 = 0 then p % 105 = 29 ∨ p % 105 = 44 ∨ p % 105 = 59 ∨ p % 105 = 74
  else p % 105 = 44 ∨ p % 105 = 59 ∨ p % 105 = 104

private def smallCoprime (n : ℕ) : Prop := n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0

private theorem smallCoprime_of_prime {n : ℕ} (h : n.Prime) (hn : 7 < n) : smallCoprime n :=
  ⟨prime_mod_ne_zero h (by decide) (by omega), prime_mod_ne_zero h (by decide) (by omega),
    prime_mod_ne_zero h (by decide) hn⟩

private theorem smallCoprime_congr {a b : ℕ} (h : a ≡ b [MOD 105]) (hb : smallCoprime b) :
    smallCoprime a := by
  obtain ⟨h3, h5, h7⟩ := hb
  have he3 := h.of_dvd (by decide : 3 ∣ 105)
  have he5 := h.of_dvd (by decide : 5 ∣ 105)
  have he7 := h.of_dvd (by decide : 7 ∣ 105)
  unfold Nat.ModEq at he3 he5 he7
  exact ⟨he3 ▸ h3, he5 ▸ h5, he7 ▸ h7⟩

private theorem residue_table : ∀ e : Fin 12, ∀ r : Fin 105,
    smallCoprime r.val → smallCoprime (r.val + 2) → smallCoprime (first e.val r.val) →
    smallCoprime (reverse e.val r.val) → e.val % 2 = 1 ∧ admissible e.val r.val := by
  unfold smallCoprime first reverse admissible
  decide +kernel

private theorem sieve {k p : ℕ} (hl : 7 < p) (hp : p.Prime) (hq : (p + 2).Prime)
    (hfirst : (first k p).Prime) (hreverse : (reverse k p).Prime) :
    k % 2 = 1 ∧ admissible k p := by
  let e : Fin 12 := ⟨k % 12, Nat.mod_lt _ (by decide)⟩
  let r : Fin 105 := ⟨p % 105, Nat.mod_lt _ (by decide)⟩
  have he : 2 ^ e.val ≡ 2 ^ k [MOD 105] := pow_period k
  have hr : r.val ≡ p [MOD 105] := Nat.mod_modEq _ _
  have hf : first e.val r.val ≡ first k p [MOD 105] := (hr.mul he).add (hr.add_right 2)
  have hs : reverse e.val r.val ≡ reverse k p [MOD 105] := ((hr.add_right 2).mul he).add hr
  have hlf : 7 < first k p := by unfold first; omega
  have hls : 7 < reverse k p := by unfold reverse; omega
  have h := residue_table e r
    (smallCoprime_congr hr (smallCoprime_of_prime hp hl))
    (smallCoprime_congr (hr.add_right 2) (smallCoprime_of_prime hq (by omega)))
    (smallCoprime_congr hf (smallCoprime_of_prime hfirst hlf))
    (smallCoprime_congr hs (smallCoprime_of_prime hreverse hls))
  have h₂ : (k % 12) % 2 = k % 2 := by omega
  have h₃ : (k % 12) % 3 = k % 3 := by omega
  simpa only [e, r, admissible, h₂, h₃, Nat.mod_mod] using h

/-- Every larger term has a common odd width and one of the seven listed residue possibilities. -/
theorem term_restrictions {p : ℕ} (hl : 7 < p) (hp : T p) :
    (p + 2).size = p.size ∧ p.size % 2 = 1 ∧ admissible p.size p := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
  have he := same_size h₁ h₂ (by omega)
  rw [he] at h₃
  exact ⟨he, sieve hl h₁ h₂ h₃ h₄⟩

private def leftCandidate (k p : ℕ) : Prop :=
  2 ^ (k - 1) ≤ p ∧ p + 2 < 2 ^ k ∧ k % 2 = 1 ∧ admissible k p ∧
    p.Prime ∧ (p + 2).Prime ∧ (first k p).Prime

/-- Arbitrarily large binary widths have a sieved twin with prime forward concatenation. -/
def H1 : Prop := ∀ N : ℕ, ∃ k p : ℕ, 15 ≤ k ∧ N < k ∧ leftCandidate k p

/-- In a width at least 15 admitting a forward-prime twin, some such twin also passes the reverse test. -/
def H2 : Prop := ∀ k : ℕ, 15 ≤ k → (∃ p, leftCandidate k p) →
  ∃ p, leftCandidate k p ∧ (reverse k p).Prime

private theorem size_of_band {k p : ℕ} (hk : 0 < k) (hl : 2 ^ (k - 1) ≤ p)
    (hu : p < 2 ^ k) : p.size = k := by
  have h₁ := Nat.lt_size.mpr hl
  have h₂ := Nat.size_le.mpr hu
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232239.main := by
  intro h₁ h₂
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨k, q, hk, hN, hq⟩ := h₁ N.size
  obtain ⟨p, ⟨hl, hu, _, _, hp, hnext, hfirst⟩, hreverse⟩ := h₂ k hk ⟨q, hq⟩
  have hs := size_of_band (by omega : 0 < k) hl (by omega : p < 2 ^ k)
  have ht := size_of_band (by omega : 0 < k) (show 2 ^ (k - 1) ≤ p + 2 by omega) hu
  have hgt : N < p := by
    by_contra! hle
    have hsz := Nat.size_le_size hle
    omega
  refine ⟨p, ?_, hgt⟩
  show T p
  exact ⟨hp, hnext, ht.symm ▸ hfirst, hs.symm ▸ hreverse⟩

end OMA.R_oeis_a232239_R1
