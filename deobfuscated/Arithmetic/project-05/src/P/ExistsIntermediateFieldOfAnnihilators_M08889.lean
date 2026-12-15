module
public import P.GrowthDualityHypotheses_M48503

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_local_valuation_bound
open Module

theorem exists_intermediate_field_of_annihilators {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {ν : Type}
    [Fintype ν] (e : ν → E) (d : ν → ℕ)
    (hd : ∀ l, ∃ p : Polynomial F, p ≠ 0 ∧ p.natDegree ≤ d l ∧ Polynomial.aeval (e l) p = 0) :
    ∃ (F' : IntermediateField F E) (_ : NumberField F'), (∀ l, e l ∈ F') ∧ finrank F F' ≤ ∏ l, d l := by
  classical
  have hint : ∀ l, IsIntegral F (e l) := fun l => by
    obtain ⟨p, hp0, -, hpe⟩ := hd l
    exact (IsAlgebraic.isIntegral ⟨p, hp0, hpe⟩)
  have bounded_field_representation_one : ∀ l, finrank F (IntermediateField.adjoin F {e l}) ≤ d l := fun l => by
    obtain ⟨p, hp0, hpd, hpe⟩ := hd l
    rw [IntermediateField.adjoin.finrank (hint l)]
    exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F (e l) hp0 hpe)).trans hpd
  have hfin : ∀ s : Finset ν,
      finrank F (IntermediateField.adjoin F (e '' (s : Set ν))) ≤ ∏ l ∈ s, d l := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty, Finset.prod_empty,
        IntermediateField.finrank_bot]
    | insert a s ha ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
        Finset.prod_insert ha]
      exact (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul (bounded_field_representation_one a) ih)
  refine ⟨IntermediateField.adjoin F (Set.range e), ?_, fun l => IntermediateField.subset_adjoin F _ ⟨l, rfl⟩, ?_⟩
  · have : FiniteDimensional F (IntermediateField.adjoin F (Set.range e)) :=
      IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨l, rfl⟩; exact hint l)
    have : CharZero (IntermediateField.adjoin F (Set.range e)) :=
      charZero_of_injective_algebraMap (algebraMap F _).injective
    have : FiniteDimensional ℚ (IntermediateField.adjoin F (Set.range e)) := Module.Finite.trans F _
    exact ⟨⟩
  · have h := hfin Finset.univ
    rwa [Finset.coe_univ, Set.image_univ] at h

end Corollaries_1.LogCotangent_1.growth_duality_local_valuation_bound
