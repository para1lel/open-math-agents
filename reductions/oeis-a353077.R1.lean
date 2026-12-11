import OMAStatements.S_oeis_a353077

namespace OMA.R_oeis_a353077_R1

open OMA.S_oeis_a353077

private theorem cover_of_injective {k : ℕ} {S : Finset (ZMod (k * (k - 1) + 1))}
    (size : S.card = k)
    (inj : Set.InjOn (fun p => p.1 - p.2)
      (↑S.offDiag : Set (ZMod (k * (k - 1) + 1) × ZMod (k * (k - 1) + 1)))) : HasSolution k := by
  let D := S.offDiag.image fun p => p.1 - p.2
  let NZ := (Finset.univ : Finset (ZMod (k * (k - 1) + 1))).erase 0
  have subs : D ⊆ NZ := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2, Finset.mem_univ _⟩
  have Dcard : D.card = k * (k - 1) := by
    rw [Finset.card_image_of_injOn inj, Finset.offDiag_card, size, Nat.mul_sub_one]
  have NZcard : NZ.card = k * (k - 1) := by
    simp [NZ, ZMod.card]
  have deq := Finset.eq_of_subset_of_card_le subs (NZcard.trans Dcard.symm).le
  refine ⟨S, size, fun d hd => ?_⟩
  have memD : d ∈ D := deq.symm ▸ Finset.mem_erase.mpr ⟨hd, Finset.mem_univ _⟩
  obtain ⟨p, hp, diff⟩ := Finset.mem_image.mp memD
  apply Finset.card_eq_one.mpr
  refine ⟨p, ?_⟩
  ext q
  rw [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨hq, qdiff⟩ => inj hq hp (qdiff.trans diff.symm), fun h => h.symm ▸ ⟨hp, diff⟩⟩

private theorem normalize {k : ℕ} (hk : 3 ≤ k) (solution : HasSolution k) :
    ∃ S : Finset (ZMod (k * (k - 1) + 1)), S.card = k ∧ 0 ∈ S ∧ 1 ∈ S ∧
      Set.InjOn (fun p => p.1 - p.2)
        (↑S.offDiag : Set (ZMod (k * (k - 1) + 1) × ZMod (k * (k - 1) + 1))) := by
  let _ : Fact (1 < k * (k - 1) + 1) := ⟨by
    have positive : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
    omega⟩
  obtain ⟨S, size, unique⟩ := solution
  have diffInj : Set.InjOn (fun p => p.1 - p.2)
      (↑S.offDiag : Set (ZMod (k * (k - 1) + 1) × ZMod (k * (k - 1) + 1))) := by
    intro p hp q hq eq
    have nd : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2
    obtain ⟨u, singleton⟩ := Finset.card_eq_one.mp (unique _ nd)
    have P : p ∈ S.offDiag.filter (fun q => q.1 - q.2 = p.1 - p.2) :=
      Finset.mem_filter.mpr ⟨hp, rfl⟩
    have Q : q ∈ S.offDiag.filter (fun q => q.1 - q.2 = p.1 - p.2) :=
      Finset.mem_filter.mpr ⟨hq, eq.symm⟩
    rw [singleton, Finset.mem_singleton] at P Q
    exact P.trans Q.symm
  have existsPair : (S.offDiag.filter (fun q => q.1 - q.2 = 1)).Nonempty :=
    Finset.card_pos.mp (by rw [unique 1 one_ne_zero]; decide)
  obtain ⟨p, hp⟩ := existsPair
  have hp' := Finset.mem_filter.mp hp
  obtain ⟨left, right, _⟩ := Finset.mem_offDiag.mp hp'.1
  let shift (x : ZMod (k * (k - 1) + 1)) := x - p.2
  have shiftInj : Function.Injective shift := fun _ _ eq => sub_left_inj.mp eq
  refine ⟨S.image shift, (Finset.card_image_of_injective S shiftInj).trans size,
    Finset.mem_image.mpr ⟨p.2, right, sub_self _⟩,
    Finset.mem_image.mpr ⟨p.1, left, hp'.2⟩, ?_⟩
  rintro ⟨a, b⟩ h₁ ⟨c, d⟩ h₂ eq
  obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp h₁
  obtain ⟨hc, hd, hcd⟩ := Finset.mem_offDiag.mp h₂
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
  change shift a' - shift b' = shift c' - shift d' at eq
  have original : a' - b' = c' - d' := by
    dsimp [shift] at eq
    abel_nf at eq ⊢
    exact eq
  have same := diffInj
    (Finset.mem_offDiag.mpr ⟨ha', hb', fun h => hab (congrArg shift h)⟩ : (a', b') ∈ S.offDiag)
    (Finset.mem_offDiag.mpr ⟨hc', hd', fun h => hcd (congrArg shift h)⟩ : (c', d') ∈ S.offDiag)
    original
  exact congrArg (fun z => (shift z.1, shift z.2)) same

/-- Construct normalized difference-injective sets in the Singer parameter range. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → IsPrimePow (k - 1) →
    ∃ S : Finset (ZMod (k * (k - 1) + 1)), S.card = k ∧ 0 ∈ S ∧ 1 ∈ S ∧
      Set.InjOn (fun p => p.1 - p.2)
        (↑S.offDiag : Set (ZMod (k * (k - 1) + 1) × ZMod (k * (k - 1) + 1)))

/-- A set containing zero and one cannot attain the ordered difference bound
unless its order is a prime power. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ S : Finset (ZMod (k * (k - 1) + 1)),
    S.card = k → 0 ∈ S → 1 ∈ S →
    Set.InjOn (fun p => p.1 - p.2)
      (↑S.offDiag : Set (ZMod (k * (k - 1) + 1) × ZMod (k * (k - 1) + 1))) → IsPrimePow (k - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353077.main := by
  intro singer obstruction k hk
  constructor
  · intro absent primepow
    obtain ⟨S, size, _, _, inj⟩ := singer k hk primepow
    exact absent (cover_of_injective size inj)
  · intro notPrime solution
    obtain ⟨S, size, zero, one, inj⟩ := normalize hk solution
    exact notPrime (obstruction k hk S size zero one inj)

end OMA.R_oeis_a353077_R1
