module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.DedekindIdealConditionHolds_M78151

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.dedekind_domain_ideal_condition
open NumberField

def algebraic_mem_range_of_proper_flat_model : Prop := ∀ (L K F : Type) [Field L] [Field K] [Algebra L K] [Field F] [Algebra base_field F]
  (a : L →+* base_field) (ψ : K →+* F), ProperFlatModel a ψ → ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)

def finite_dimensional_over_coordinate_adjoin : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) (m : AffineFunctionFieldModel L K g),
  FiniteDimensional (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K

end w_arith.AbelianHeights_1.Dual.dedekind_domain_ideal_condition
