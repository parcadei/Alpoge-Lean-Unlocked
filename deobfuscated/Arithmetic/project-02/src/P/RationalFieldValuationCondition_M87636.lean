import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

theorem rational_field_valuation_condition : valuation_ring_condition_4 := by
  intro k _ hk hc
  refine ⟨hk, hc, RatFunc.X, RatFunc.transcendental_X, ?_⟩
  have : FunctionField k (RatFunc k) := Module.Finite.self (RatFunc k)
  exact FunctionField.FiniteDimensional.adjoin_X

end w_arith.IntermediateFieldIndependence_2
