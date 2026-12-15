import P.SymplecticCoordinateFormula_M15101
import P.ValuationComparisonOfLinearForms_M96277
import P.IntegralBaseOfPositiveLevel_M92028
set_option autoImplicit false

namespace is_admissible_matrix.G
open SiegelGeometry
theorem finite_rat_of_valuation_growth (G : ValuationGrowthHypotheses) : padic_complex_absolute_value_hypothesis := exists_computable_theta_level G.f.coefficient_norm_1 G.f.matrix_nondegenerate
theorem matrix_submodule_of_integral_polynomials (G : ValuationGrowthHypotheses) (F : ComplexMatrixIdentities) (h : analytic_continuation_hypothesis_1) (b : vector_submodule_of_matrix) : matrix_submodule_condition_5 := matrix_condition_of_span_reduction G.f.coefficient_norm_1 F.continuous_group_condition h b
theorem integer_matrix_of_valuation_growth (G : ValuationGrowthHypotheses) (F : ComplexMatrixIdentities) (b : vector_submodule_of_matrix) : analytic_polynomial_condition_54 := integer_condition_of_span_reduction G.f.coefficient_norm_1 G.f.matrix_nondegenerate F.group_field_condition F.continuous_group_condition F.analytic_continuity_1 b
theorem analytic_polynomial_of_integral_data (G : ValuationGrowthHypotheses) (F : ComplexMatrixIdentities) (h : analytic_continuation_hypothesis_1) (b : vector_submodule_of_matrix) : polynomial_atlas_evaluation_condition := analytic_condition_of_span_reduction G.f.coefficient_norm_1 G.f.matrix_nondegenerate F.group_field_condition F.continuous_group_condition h b
theorem matrix_submodule_of_integral_data (G : ValuationGrowthHypotheses) (F : ComplexMatrixIdentities) (h : analytic_continuation_hypothesis_1) (b : vector_submodule_of_matrix) : invariant_valuation_matrix_submodule_condition :=
  matrix_continuation G.f.coefficient_norm_1 G.f.matrix_nondegenerate G.f.exponential_coordinates_2 G.f.lie_normalizer_reduction G.f.siegel_group_condition G.geometric_reduction_of_algebraic_tower
    (finite_place_chordal_distance_properties.T.continuous_polynomial_of_lie_reduction G.f.coefficient_norm_1 G.f.period_coordinates_3 G.f.exponential_coordinates_2 G.f.lie_trace_nondegenerate_1 G.f.siegel_polynomial_continuity G.f.lie_normalizer_reduction G.f.siegel_matrix_data) G.conj F.scalar_field_condition F.group_field_condition F.continuous_group_condition F.analytic_matrix_condition_20 F.module_condition_1 F.analytic_matrix_condition_3 F.analytic_continuity_19
    h b (matrix_submodule_of_integral_polynomials G F h b) (analytic_polynomial_of_integral_data G F h b) (integer_matrix_of_valuation_growth G F b)
theorem analytic_polynomial_of_integral (G : ValuationGrowthHypotheses) (F : ComplexMatrixIdentities) (h : analytic_continuation_hypothesis_1) (b : vector_submodule_of_matrix) : conjugate_lift_and_filtered_expansion := graded_generators_of_bounded G.f.coefficient_norm_1 b (matrix_submodule_of_integral_polynomials G F h b)
end is_admissible_matrix.G
