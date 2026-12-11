import OMAStatements.S_mo_110925

-- Reduction mo-110925.R1 of Endomorphisms of degree d on a sphere with infinite fibers on a dense subset
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_110925_R1

open CategoryTheory

-- A surjective sphere endomorphism of prescribed degree.
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ d : ℕ, 2 ≤ d →
    ∃ f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n,
      Function.Surjective f ∧
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).map f =
          d • 𝟙 (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) n).obj
            (ModuleCat.of ℤ ℤ)).obj (TopCat.sphere.{0} n))

-- A space-filling curve on the sphere times an interval.
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ p : C(unitInterval, TopCat.sphere.{0} n × unitInterval), Function.Surjective p

-- An embedded arc on which any curve can be installed by homotoping the identity.
def H3 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ j : C(unitInterval, TopCat.sphere.{0} n), Topology.IsEmbedding j ∧
      ∀ g : C(unitInterval, TopCat.sphere.{0} n),
        ∃ e : C(TopCat.sphere.{0} n, TopCat.sphere.{0} n),
          e.Homotopic (ContinuousMap.id _) ∧ ∀ t, e (j t) = g t

-- A self-map homotopic to the identity induces the identity in top homology.
def H4 : Prop :=
  ∀ (n : ℕ) (e : C(TopCat.sphere.{0} n, TopCat.sphere.{0} n)),
    e.Homotopic (ContinuousMap.id _) →
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom e) =
        𝟙 (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) n).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.sphere.{0} n))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_110925.main := by
  intro hDegree hPeano hExtend hHomology n hn d hd
  obtain ⟨f, hf, hdeg⟩ := hDegree n hn d hd
  obtain ⟨p, hp⟩ := hPeano n hn
  obtain ⟨j, hj, hext⟩ := hExtend n hn
  let g : C(unitInterval, TopCat.sphere.{0} n) := ⟨Prod.fst ∘ p, p.continuous.fst⟩
  obtain ⟨e, he, hagree⟩ := hext g
  let E : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n := TopCat.ofHom e
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) n).obj
    (ModuleCat.of ℤ ℤ)
  have hE : F.map E = 𝟙 (F.obj (TopCat.sphere.{0} n)) := hHomology n e he
  refine ⟨E ≫ f, ?_, Set.univ, dense_univ, ?_⟩
  · calc
      F.map (E ≫ f) = F.map E ≫ F.map f := F.map_comp E f
      _ = F.map f := by rw [hE, Category.id_comp]
      _ = d • 𝟙 (F.obj (TopCat.sphere.{0} n)) := hdeg
  · intro x _
    obtain ⟨y, hy⟩ := hf x
    choose s hs using fun u : unitInterval => hp (y, u)
    have hsInjective : Function.Injective s := by
      intro u v huv
      have h := congrArg (fun t : unitInterval => (p t).2) huv
      change (p (s u)).2 = (p (s v)).2 at h
      simpa only [hs] using h
    have : Infinite unitInterval := Set.Icc.infinite (show (0 : ℝ) < 1 from zero_lt_one)
    apply Set.infinite_of_injective_forall_mem (hj.injective.comp hsInjective)
    intro u
    change f (e (j (s u))) = x
    rw [hagree]
    change f (p (s u)).1 = x
    simpa only [hs] using hy

end OMA.R_mo_110925_R1
