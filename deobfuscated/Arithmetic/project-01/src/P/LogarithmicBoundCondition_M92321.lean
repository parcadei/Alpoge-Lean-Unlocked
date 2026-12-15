import P.ExistsChartForParameterFiber_M91011

namespace w_arith.AllDegreesForm_1
open AbcStatement_1

def real_log_bound_condition_1 : Prop := ∀ (P : AbcStatement_1.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.is_regular_differential m k (f i)) →
  ∀ ε > 0, ∃ (U : P.CoordinateSubalgebra f) (B : ℕ), ∀ d : ℕ,
    P.coordinate_approximation_condition_1 m k U d ε fun L => B * ((1 + Real.log d) ^ B + L / d)

def logarithmic_bound_condition_3 : Prop := ∀ (P : AbcStatement_1.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.is_regular_differential m k (f i)) →
  ∀ ε > 0, ∃ (U : P.CoordinateSubalgebra f) (C : ℝ), ∀ d : ℕ, P.coordinate_approximation_condition_1 m k U d ε fun L => C * (1 + L)

end w_arith.AllDegreesForm_1
