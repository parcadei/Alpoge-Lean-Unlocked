import P.FinitePadicDifferentialData_M98757

namespace w_arith.ValuedFieldExtensions_5.EquivariantVectorCovectorFamily

open SmoothCurve_1

theorem block_evaluation_bound (h1 : valuation_fiber_condition_1) (h2 : valued_subfield_condition_18) (h3 : quartic_model_of_slope_and_height_bounds) (h4 : valuation_support_condition_1) (h5 : valuation_reduction_condition_3)
    (abv_100 : integral_valuation_implication) (h7 : valuation_tower_of_padic_differential_data) (h_loc_9582 : intermediate_valuation_condition_40) : SlopeComparisonHypotheses → witt_homogeneous_certificate.exists_derivation_intertwining_aeval → witt_homogeneous_certificate.polynomial_map_family_condition →
    witt_homogeneous_certificate.linear_system_solution_quot_size_bound → witt_homogeneous_certificate.number_field_height_condition → valuation_restriction_property := fun b j r c s =>
  h_loc_9582 b (h2 j h1) (h3 b) h4 (h7 b (h5 r c s) (abv_100 c))

end w_arith.ValuedFieldExtensions_5.EquivariantVectorCovectorFamily
