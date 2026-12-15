import P.ExistsAnalyticInverseAdd_M88610
import P.FractionFieldEvaluation_M19080
import P.SpecialLinearDimensionBound_M53724
import P.ValuationOfLieReduction_M18732

set_option autoImplicit false

namespace differentiable_function_integral_estimate.J
open SiegelGeometry BasicData

theorem height_estimate_of_quartic_duplication : rational_local_matrix_span_bound :=
  is_admissible_matrix.period_coordinate_list.submodule_of_analytic_continuation_1 (coefficient_norm_of_paired_core ⟨⟩) (nondegenerate_matrix_conditions_of_core ⟨⟩) (exponential_coordinates_of_paired_core ⟨⟩) (lie_trace_nondegeneracy_of_paired_core ⟨⟩) (siegel_abs_val_of_core ⟨⟩) (type_a_root_relations_of_paired_core ⟨⟩) (finite_place_chordal_distance_properties.T.affine_height_le_of_pullback_vanishes
    (coefficient_norm_of_paired_core ⟨⟩) (period_coordinates_of_paired ⟨⟩) (lie_trace_nondegeneracy_of_paired_core ⟨⟩) (polynomial_continuity_of_core ⟨⟩) (padic_comparison_of_core ⟨⟩) (continuous_bound_of_paired_core ⟨⟩) (polynomial_continuity_of_core_1 ⟨⟩))
    (admissible_field_property_of_paired_core ⟨⟩) (group_field_of_paired_core ⟨⟩) (continuous_group_of_paired_core ⟨⟩) (admissible_continuity_of_core_1 ⟨⟩) (admissible_mod_of_core ⟨⟩) (analytic_condition_of_paired ⟨⟩) (continuation_of_paired_core ⟨⟩)
    (analytic_extension_of_core ⟨⟩) (is_admissible_matrix.PointedDifferentialAlgebra.special_linear_dimension_bound) (number_field_polynomial_spec_2) (is_admissible_matrix.C.integral_estimate_of_matrix_condition (valuation_growth_of_paired_core ⟨⟩) (complex_matrix_identities ⟨⟩) (matrix_vector_submodule_of_paired_core ⟨⟩) (admissible_weight_of_core ⟨⟩)
    (matrix_field_of_paired_core ⟨⟩))

end differentiable_function_integral_estimate.J
