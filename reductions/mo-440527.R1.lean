import OMAStatements.S_mo_440527

namespace OMA.R_mo_440527_R1

open OMA.S_mo_440527

/-- Orders used in the explicit finite factorization certificates. -/
private def certificateOrders : List ℕ :=
  [60, 168, 360, 504, 660, 1092, 2448, 2520, 3420, 4080, 5616, 6072,
    7920, 9828, 14880, 32736, 34440, 51888, 95040, 102660, 178920, 443520, 1451520, 174182400, 4585351680, 3311126603366400]

/-- Numerical exclusion for finite simple orders outside the proposed list. -/
def H1 : Prop :=
  ∀ m ∈ simpleOrders, IsProductOfSimpleOrders m →
    (∃ n : ℕ, 9 ≤ n ∧ m = n.factorial / 2) ∨ m ∈ sporadicOrders

/-- Alternating orders in the infinite range admit simple-order products. -/
def H2 : Prop := ∀ n : ℕ, 18 ≤ n → IsProductOfSimpleOrders (n.factorial / 2)

/-- Each number in the finite factorization certificates is realized as the
    order of a nonabelian finite simple group. -/
def H3 : Prop := ∀ k ∈ certificateOrders, k ∈ simpleOrders

/-- In the range in question, the alternating order determines the simple group. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G → (∃ a b : G, a * b ≠ b * a) →
    ∀ n : ℕ, 9 ≤ n → Nat.card G = n.factorial / 2 → Nonempty (G ≃* alternatingGroup (Fin n))

section

private theorem productOfCertificates (h : H3) (l : List ℕ) (hlen : 2 ≤ l.length)
    (hm : ∀ k ∈ l, k ∈ certificateOrders) : IsProductOfSimpleOrders l.prod :=
  ⟨l, hlen, fun k hk => h k (hm k hk), rfl⟩

private theorem alternatingSmall (h : H3) (n : ℕ) (hlo : 9 ≤ n) (hhi : n < 18) :
    IsProductOfSimpleOrders (n.factorial / 2) := by
  interval_cases n
  · exact productOfCertificates h [360, 504] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [60, 60, 504] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [60, 504, 660] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [60, 504, 7920] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [360, 1092, 7920] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [168, 360, 660, 1092] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [360, 660, 1092, 2520] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [60, 360, 1092, 443520] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [168, 360, 660, 1092, 4080] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)

private theorem sporadicProducts (h : H3) (m : ℕ) (hm : m ∈ sporadicOrders) :
    IsProductOfSimpleOrders m := by
  simp only [sporadicOrders, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact productOfCertificates h [60, 60, 168] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [60, 168, 5616, 7920] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [5616, 7920, 1451520] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [360, 504, 3420, 9828, 14880] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [60, 2448, 6072, 4585351680] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [60, 60, 1092, 6072, 174182400] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [60, 60, 60, 3420, 32736, 51888, 3311126603366400] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  · exact productOfCertificates h [60, 60, 1092, 1092, 1092, 2448, 3420, 14880, 34440, 51888, 95040, 102660, 178920, 443520] (by decide)
      (by intro k hk; simp only [certificateOrders, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_440527.main := by
  intro h1 h2 h3 h4 G _ _ hsimple hnoncomm
  constructor
  · intro hp
    have hm : Nat.card G ∈ simpleOrders := ⟨G, ‹Group G›, ‹Finite G›, hsimple, hnoncomm, rfl⟩
    rcases h1 (Nat.card G) hm hp with ⟨n, hn, he⟩ | hs
    · exact Or.inl ⟨n, hn, h4 G hsimple hnoncomm n hn he⟩
    · exact Or.inr hs
  · rintro (⟨n, hn, ⟨e⟩⟩ | hs)
    · let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
      by_cases hd : 18 ≤ n
      · exact h2 n hd
      · exact alternatingSmall h3 n hn (by omega)
    · exact sporadicProducts h3 _ hs

end OMA.R_mo_440527_R1
