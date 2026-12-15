import P.ExistsColumnChoiceForDetProduct_M91874
import P.PolynomialExpressionBoundMapOfMonomial_M32615

set_option autoImplicit false

noncomputable section

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem measure_bound_of_analytic : AnalyticHypotheses → exterior_operator_transformation_law := by
  intro h n V _ _ _ G
  exact ⟨coefficientNorm_1.bound G h.period_function_space h.G2 h.level_subgroup h.bounded_integral_relation_of_rational, fun τ W w W' φ u y hτ hφ hu h0 =>
    coefficientNorm_1.pullback_vanishes_and_smooth G h.exists_preimage_of_mem_degree_zero h.assemble_complex_blocks h.decode_assignment h.E2 hτ h.G2 hφ hu h0⟩

end ProjectiveVarieties_1.centralizes_rational_vector
