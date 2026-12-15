import P.TenVariableDegreeInduction_M91252

namespace w_arith.dyadic_derivation_condition

theorem local_degree_estimate : local_degree_bound_1 := by
  intro hR k K _ _ _ _ O E p τ T hk hτ
  exact ValuationIdeals.intermediate_field_valuation_reduction (L := AlgebraicClosure K) hR O E τ T hk hτ

end w_arith.dyadic_derivation_condition
