import P.ExistsChartForParameterFiber_M91011

namespace w_arith.IndependentTriple
open AbcStatement_1

def finite_index_condition_47 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.is_regular_differential m k (f i)) →
  ∀ ε > 0, ∃ (U : P.CoordinateSubalgebra f) (B : ℝ), ∀ d, ∃ C : ℝ, P.coordinate_approximation_condition_1 m k U d ε fun L => B * (L / d) + C

end w_arith.IndependentTriple
