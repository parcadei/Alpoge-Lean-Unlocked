module
public import P.SeparatingFormFamily_M18303
public import P.CountingScaleBounds_M90614

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion.GeometricAuxiliaryHypotheses
open w_arith.tower_pairing_criterion

def is_defined_over_subfield : Prop := valuation_absolute_value_comparison_1 → reduced_period_basis_and_differential_laws → ∀ n, BoundedCurveFrames n → exponent_growth_condition n

def arithmetic_condition_6 : Prop := ∀ n, BoundedCurveFrames n → field_degree_growth_condition n

end w_arith.tower_pairing_criterion.GeometricAuxiliaryHypotheses
