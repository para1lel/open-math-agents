import OMAReductions.R_mo_363012_R1

-- Step mo-363012.R1.H1: hypothesis H1 of reduction mo-363012.R1
-- Credit: @para1lel
-- H1 := ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → y ≤ 390 →   pi2 (x+y) ≤ pi2 x + pi2 y + 1

/-! A finite residue sieve for all short translates, anchored at their first twin prime. -/

namespace ShortTwinInterval
open OMA.S_mo_363012

private abbrev Twin (a : ℕ) := a.Prime ∧ (a+2).Prime
private def passes (p r i : ℕ) : Bool := (r+i)%p != 0 && (r+i+2)%p != 0
private def primes : List ℕ := [2,3,5,7,11,13,17]

private def certify (cap : ℕ) (s : List ℕ) : List ℕ → Bool
  | [] => decide (s.length ≤ cap)
  | p::ps => decide (s.length ≤ cap) || (List.range p).all fun r =>
      !passes p r 0 || certify cap (s.filter (passes p r)) ps

private theorem passes_twin {p a i : ℕ} (hp : 2 ≤ p) (ha : p < a) (ht : Twin (a+i)) :
    passes p (a%p) i := by
  have h (m : ℕ) (hm : m.Prime) (hlt : p < m) : m%p ≠ 0 := by
    intro hz
    have := (Nat.dvd_prime_two_le hm hp).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have h₁ := h _ ht.1 (by omega)
  have h₂ := h _ ht.2 (by omega)
  simpa [passes, Nat.add_assoc, Nat.mod_add_mod] using And.intro h₁ h₂

private theorem sound {a cap : ℕ} (ha : 17 < a) (ht : Twin a) (ps s : List ℕ)
    (hp : ∀ p ∈ ps, 2 ≤ p ∧ p ≤ 17) (hc : certify cap s ps) :
    s.countP (fun i => decide (Twin (a+i))) ≤ cap := by
  induction ps generalizing s with
  | nil => exact List.countP_le_length.trans (of_decide_eq_true hc)
  | cons p ps ih =>
    by_cases hlen : s.length ≤ cap
    · exact List.countP_le_length.trans hlen
    have hpr := hp p (by simp)
    have h0 := passes_twin (i := 0) hpr.1 (by omega : p < a) (by simpa using ht)
    simp only [certify, decide_eq_false hlen, Bool.false_or, List.all_eq_true] at hc
    have hres := hc (a%p) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    simp only [h0, Bool.not_true, Bool.false_or] at hres
    have H := ih _ (fun q hq => hp q (by simp [hq])) hres
    rw [List.countP_filter] at H
    refine le_trans (le_of_eq (List.countP_congr ?_)) H
    intro i _
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨h, passes_twin hpr.1 (by omega) h⟩, And.left⟩

private theorem window {Y cap : ℕ} (hc : certify cap (List.range Y) primes)
    (y a : ℕ) (hy : y ≤ Y) (ha : 17 < a) : Nat.count (fun i => Twin (a+i)) y ≤ cap := by
  induction y generalizing a with
  | zero => simp
  | succ y ih =>
    by_cases ht : Twin a
    · apply (Nat.count_monotone _ hy).trans
      exact sound ha ht _ _ (by decide) hc
    · rw [Nat.count_succ']
      simpa [ht, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (a+1) (by omega) (by omega)

private def intervals : List (ℕ × ℕ × ℕ) :=
  [(2,2,1),(3,4,2),(5,10,3),(11,16,4),(17,28,5),(29,40,6),(41,58,7),
   (59,70,8),(71,100,9),(101,106,10),(107,136,11),(137,148,12),(149,178,13),
   (179,190,14),(191,196,15),(197,226,16),(227,238,17),(239,268,18),
   (269,280,19),(281,310,20),(311,346,21),(347,390,22)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : intervals.all (fun (lo,hi,k) =>
    certify k (List.range hi) primes && decide (k ≤ pi2 lo+1)) := by decide

set_option maxRecDepth 10000 in
private theorem covered : ∀ v : Fin 391, 2 ≤ v.val → intervals.any
    (fun (lo,hi,_) => decide (lo ≤ v.val ∧ v.val ≤ hi)) := by decide

private theorem large {x y : ℕ} (hx : 17 ≤ x) (hy : 2 ≤ y) (hy' : y ≤ 390) :
    pi2 (x+y) ≤ pi2 x + pi2 y + 1 := by
  obtain ⟨⟨lo,hi,k⟩, hm, hs⟩ := List.any_eq_true.mp (covered ⟨y, by omega⟩ hy)
  obtain ⟨hl,hh⟩ := of_decide_eq_true hs
  change lo ≤ y at hl
  change y ≤ hi at hh
  have hrow := List.all_eq_true.mp checked (lo,hi,k) hm
  change (certify k (List.range hi) primes && decide (k ≤ pi2 lo+1)) = true at hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hcert,hcard⟩ := hrow
  have H := window hcert y (x+1) hh (by omega)
  have eqn (n : ℕ) : pi2 n = Nat.count Twin (n+1) := (Nat.count_eq_card_filter_range _ _).symm
  have hle : pi2 lo ≤ pi2 y := by rw [eqn, eqn]; exact Nat.count_monotone _ (by omega)
  rw [eqn (x+y), show x+y+1 = (x+1)+y by omega, Nat.count_add, ← eqn]
  omega

end ShortTwinInterval

theorem OMA.solution : OMA.R_mo_363012_R1.H1 := by
  intro x y hx hy hbound
  by_cases h : 17 ≤ x
  · exact ShortTwinInterval.large h hy hbound
  by_cases h' : 17 ≤ y
  · simpa [Nat.add_comm] using ShortTwinInterval.large h' hx (by omega : x ≤ 390)
  have small : ∀ a b : Fin 17, 2 ≤ a.val → 2 ≤ b.val →
      S_mo_363012.pi2 (a.val+b.val) ≤ S_mo_363012.pi2 a.val + S_mo_363012.pi2 b.val + 1 := by decide
  exact small ⟨x, by omega⟩ ⟨y, by omega⟩ hx hy

