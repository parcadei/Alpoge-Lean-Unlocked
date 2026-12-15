import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

theorem finite_field_algebra_condition : derivation_intermediate_valuation_condition := by
  intro L K _ _ _ ⟨Y⟩
  have hadj : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range Y.x)) K :=
    ⟨fun y => by
      have hy : y ∈ IntermediateField.adjoin L (Set.range Y.x) := by
        rw [Y.integral_comparison_eq]; trivial
      exact isAlgebraic_algebraMap (⟨y, hy⟩ : IntermediateField.adjoin L (Set.range Y.x))⟩
  rw [IntermediateField.isAlgebraic_adjoin_iff_top] at hadj
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := L) (Set.range Y.x)
  have hfin : t.Finite := (Set.finite_range _).subset polynomial_criterion_of_level_bounds
  haveI := hfin.fintype
  exact ⟨Fintype.card t, _, (isTranscendenceBasis_equiv (Fintype.equivFin t).symm).mpr ht⟩

end w_arith.ValuedFieldExtensions_1
