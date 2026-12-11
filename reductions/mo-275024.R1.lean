import OMAStatements.S_mo_275024

-- Credit: @para1lel

namespace OMA.R_mo_275024_R1

open OMA.S_mo_275024

private def neg (p : MemFormula) : MemFormula := .imp p .bot
private def conj (p q : MemFormula) : MemFormula := neg (.imp p (neg q))
private def disj (p q : MemFormula) : MemFormula := .imp (neg p) q
private def ex (p : MemFormula) : MemFormula := neg (.all (neg p))
private def bicond (p q : MemFormula) : MemFormula := conj (.imp p q) (.imp q p)

/-- The free variables are the input, output, and graph, in that order. -/
private def evalFormula : MemFormula :=
  ex (conj (.mem 0 3) (ex (ex
    (conj (.all (bicond (.mem 0 2) (disj (.eq 0 4) (.eq 0 4))))
      (conj (.all (bicond (.mem 0 1) (disj (.eq 0 4) (.eq 0 5))))
        (.all (bicond (.mem 0 3) (disj (.eq 0 2) (.eq 0 1)))))))))

private lemma evalFormula_correct {M : Type} (E : M → M → Prop) (f x y : M) :
    evalFormula.realizes E (consAssignment x (consAssignment y (fun _ => f))) ↔ Eval E f x y := by
  classical
  have hex (p : MemFormula) (ρ : ℕ → M) : (ex p).realizes E ρ ↔
      ∃ z, p.realizes E (consAssignment z ρ) := by
    change (¬ ∀ z, ¬ p.realizes E (consAssignment z ρ)) ↔ _
    simp
  have hconj (p q : MemFormula) (ρ : ℕ → M) : (conj p q).realizes E ρ ↔
      p.realizes E ρ ∧ q.realizes E ρ := by
    change (¬ (p.realizes E ρ → ¬ q.realizes E ρ)) ↔ _
    tauto
  have hdisj (p q : MemFormula) (ρ : ℕ → M) : (disj p q).realizes E ρ ↔
      p.realizes E ρ ∨ q.realizes E ρ := by
    change ((¬ p.realizes E ρ) → q.realizes E ρ) ↔ _
    tauto
  have hiff (p q : MemFormula) (ρ : ℕ → M) : (bicond p q).realizes E ρ ↔
      (p.realizes E ρ ↔ q.realizes E ρ) := by
    rw [bicond, hconj]
    change ((p.realizes E ρ → q.realizes E ρ) ∧ (q.realizes E ρ → p.realizes E ρ)) ↔ _
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  simp only [evalFormula, hex, hiff, hdisj, hconj, MemFormula.realizes, consAssignment,
    Eval, Pair, UnorderedPair]
  constructor
  · rintro ⟨p, hp, s, t, hs, ht, hpair⟩
    exact ⟨p, ⟨s, t, hs, ht, hpair⟩, hp⟩
  · rintro ⟨p, ⟨s, t, hs, ht, hpair⟩, hp⟩
    exact ⟨p, hp, s, t, hs, ht, hpair⟩

private lemma pair_injective {M : Type} {E : M → M → Prop}
    {x y a b p : M} (hxy : Pair E x y p) (hab : Pair E a b p) : x = a ∧ y = b := by
  obtain ⟨s, t, hs, ht, hp⟩ := hxy
  obtain ⟨s', t', hs', ht', hp'⟩ := hab
  have xeq : x = a := by
    have hh : s = s' ∨ s = t' := (hp' s).1 ((hp s).2 (Or.inl rfl))
    have ha : E a s := hh.elim
      (fun h => h ▸ (hs' a).2 (Or.inl rfl)) (fun h => h ▸ (ht' a).2 (Or.inl rfl))
    exact ((hs a).1 ha).elim Eq.symm Eq.symm
  subst a
  have hy : y = x ∨ y = b := by
    rcases (hp' t).1 ((hp t).2 (Or.inr rfl)) with h | h
    · have hy : E y s' := h ▸ (ht y).2 (Or.inr rfl)
      exact Or.inl (((hs' y).1 hy).elim id id)
    · exact (ht' y).1 (h ▸ (ht y).2 (Or.inr rfl))
  have hb : b = x ∨ b = y := by
    rcases (hp t').1 ((hp' t').2 (Or.inr rfl)) with h | h
    · have hb : E b s := h ▸ (ht' b).2 (Or.inr rfl)
      exact Or.inl (((hs b).1 hb).elim id id)
    · exact (ht b).1 (h ▸ (ht' b).2 (Or.inr rfl))
  exact ⟨rfl, hy.elim (fun h => hb.elim (fun h' => h.trans h'.symm) Eq.symm) id⟩

private lemma image_exists {M : Type} {E : M → M → Prop} (hZF : ModelsZF E)
    {family reals pool s : M} (hfamily : FunOn E family reals pool) (hs : Sub E s reals) :
    ∃ image : M, ∀ f, E f image ↔ ∃ a, E a s ∧ Eval E family a f := by
  classical
  have total (a : M) (ha : E a s) : ∃! f, Eval E family a f := by
    obtain ⟨f, ⟨hf, hef⟩, unique⟩ := hfamily.2 a (hs a ha)
    refine ⟨f, hef, fun g heg => unique g ⟨?_, heg⟩⟩
    obtain ⟨pair, hp, hmem⟩ := heg
    obtain ⟨a', g', _, hg', hp'⟩ := hfamily.1 pair hmem
    have hpair := pair_injective hp hp'
    exact hpair.2.symm ▸ hg'
  obtain ⟨image, himage⟩ := hZF.replacement evalFormula (fun _ => family) s
    (fun a ha => (existsUnique_congr (fun f => evalFormula_correct E family a f)).2 (total a ha))
  exact ⟨image, fun f => (himage f).trans (exists_congr fun a => and_congr_right fun _ =>
    evalFormula_correct E family a f)⟩

private def DistinctSections {M : Type} (E : M → M → Prop) (w reals family pool : M) : Prop :=
  FunOn E family reals pool ∧
  (∀ a f, E a reals → Eval E family a f → MartinEligible E w reals f) ∧
  ∀ a b f g x y z, E a reals → E b reals → a ≠ b → Eval E family a f → Eval E family b g →
    E x reals → Eval E f x y → Eval E g x z → ¬ TuringEquiv E w y z

private def InternalWellOrder {M : Type} (E : M → M → Prop) (D r : M) : Prop :=
  RelOn E r D ∧
  (∀ a, E a D → Eval E r a a) ∧
  (∀ a b c, E a D → E b D → E c D → Eval E r a b → Eval E r b c → Eval E r a c) ∧
  (∀ a b, E a D → E b D → Eval E r a b ∨ Eval E r b a) ∧
  (∀ a b, E a D → E b D → Eval E r a b → Eval E r b a → a = b) ∧
  ∀ s, Sub E s D → (∃ a, E a s) → ∃ a, E a s ∧ ∀ b, E b s → Eval E r a b

private def ConeDirected {M : Type} (E : M → M → Prop) (w : M) : Prop :=
  ∀ a b, IsReal E w a → IsReal E w b → ∃ x, TuringLE E w a x ∧ TuringLE E w b x

private def Pullback {M : Type} (E : M → M → Prop) (w reals family r : M) : Prop :=
  RelOn E r reals ∧ ∀ a b f g, E a reals → E b reals →
    Eval E family a f → Eval E family b g → (Eval E r a b ↔ MartinLE E w f g)

private lemma section_order {M : Type} {E : M → M → Prop} {w reals family pool r : M}
    (hZF : ModelsZF E) (hpower : Power E w reals) (hd : ConeDirected E w)
    (hpre : MartinPrewellorder E w reals) (hs : DistinctSections E w reals family pool)
    (hr : Pullback E w reals family r) : InternalWellOrder E reals r := by
  classical
  obtain ⟨hTable, eligible, distinct⟩ := hs
  obtain ⟨hrel, compare⟩ := hr
  obtain ⟨refl, trans, total, minimum⟩ := hpre
  have output (a : M) (ha : E a reals) : ∃ f, Eval E family a f ∧ MartinEligible E w reals f := by
    obtain ⟨f, ⟨_, hf⟩, _⟩ := hTable.2 a ha
    exact ⟨f, hf, eligible a f ha hf⟩
  refine ⟨hrel, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨f, hf, hEf⟩ := output a ha
    exact (compare a a f f ha ha hf hf).2 (refl f hEf)
  · intro a b c ha hb hc hab hbc
    obtain ⟨f, hf, hEf⟩ := output a ha
    obtain ⟨g, hg, hEg⟩ := output b hb
    obtain ⟨j, hj, hEj⟩ := output c hc
    exact (compare a c f j ha hc hf hj).2 (trans f g j hEf hEg hEj
      ((compare a b f g ha hb hf hg).1 hab) ((compare b c g j hb hc hg hj).1 hbc))
  · intro a b ha hb
    obtain ⟨f, hf, hEf⟩ := output a ha
    obtain ⟨g, hg, hEg⟩ := output b hb
    exact (total f g hEf hEg).imp ((compare a b f g ha hb hf hg).2) ((compare b a g f hb ha hg hf).2)
  · intro a b ha hb hab hba
    by_contra hne
    obtain ⟨f, hf, hEf⟩ := output a ha
    obtain ⟨g, hg, hEg⟩ := output b hb
    obtain ⟨u, hu, hfg⟩ := (compare a b f g ha hb hf hg).1 hab
    obtain ⟨v, hv, hgf⟩ := (compare b a g f hb ha hg hf).1 hba
    obtain ⟨x, hux, hvx⟩ := hd u v hu hv
    have hx : E x reals := (hpower x).2 hux.2.1
    obtain ⟨y, ⟨_, hy⟩, _⟩ := hEf.1.2 x hx
    obtain ⟨z, ⟨_, hz⟩, _⟩ := hEg.1.2 x hx
    exact distinct a b f g x y z ha hb hne hf hg hx hy hz ⟨hfg x hux y z hy hz, hgf x hvx z y hz hy⟩
  · intro s hsub hs
    obtain ⟨image, himage⟩ := image_exists hZF hTable hsub
    have he : ∃ f, E f image := by
      obtain ⟨a, ha⟩ := hs
      obtain ⟨f, hf, _⟩ := output a (hsub a ha)
      exact ⟨f, (himage f).2 ⟨a, ha, hf⟩⟩
    have helig : ∀ f, E f image → MartinEligible E w reals f := by
      intro f hf
      obtain ⟨a, ha, hfa⟩ := (himage f).1 hf
      exact eligible a f (hsub a ha) hfa
    obtain ⟨f, hf, hmin⟩ := minimum image he helig
    obtain ⟨a, ha, hfa⟩ := (himage f).1 hf
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨g, hg, _⟩ := output b (hsub b hb)
    exact (compare a b f g (hsub a ha) (hsub b hb) hfa hg).2 (hmin g ((himage g).2 ⟨b, hb, hg⟩))

/-- Universality supplies a coded real-indexed family of invariant sections
that are above the identity on cones and have distinct degrees at distinct parameters. -/
def H1 : Prop := ∀ (M : Type) (E : M → M → Prop) (w reals : M),
  ModelsZF E → ModelsDC E → ModelsAD E → IsOmega E w → Power E w reals →
  UniversalTuringEquivalence E w (TuringLE E w) →
  ∃ family pool, DistinctSections E w reals family pool

/-- Turing cones have pairwise common points, and cone comparison along an
internal family of eligible functions is represented by an internal relation. -/
def H2 : Prop := ∀ (M : Type) (E : M → M → Prop) (w reals : M),
  ModelsZF E → IsOmega E w → Power E w reals → ConeDirected E w ∧
    ∀ family pool, FunOn E family reals pool →
      (∀ a f, E a reals → Eval E family a f → MartinEligible E w reals f) →
      ∃ r, Pullback E w reals family r

/-- Determinacy in a set model excludes a set-coded well-order of its reals. -/
def H3 : Prop := ∀ (M : Type) (E : M → M → Prop) (w reals : M),
  ModelsZF E → ModelsDC E → ModelsAD E → IsOmega E w → Power E w reals →
  ∀ r, ¬ InternalWellOrder E reals r

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_275024.main := by
  intro h₁ h₂ h₃ h
  obtain ⟨M, E, w, hZF, hDC, hAD, hω, huniv, hMartin⟩ := h
  obtain ⟨reals, hpower, hpre, _⟩ := hMartin
  obtain ⟨family, pool, hs⟩ := h₁ M E w reals hZF hDC hAD hω hpower huniv
  obtain ⟨hd, internal⟩ := h₂ M E w reals hZF hω hpower
  obtain ⟨r, hr⟩ := internal family pool hs.1 hs.2.1
  exact h₃ M E w reals hZF hDC hAD hω hpower r (section_order hZF hpower hd hpre hs hr)

end OMA.R_mo_275024_R1
