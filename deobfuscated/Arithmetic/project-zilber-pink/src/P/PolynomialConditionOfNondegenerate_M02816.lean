import P.CurvePointVanishingOfFiberHypotheses_M68198
import P.IntegerRingCriterionOfSaturation_M35128
import P.ValuationComparisonOfLinearForms_M68769

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace scaled_corrections_mem_valuation_subring

theorem polynomial_condition_of_nondegenerate : nondegenerate_matrix_conditions → mv_polynomial_growth_condition_1 := fun _ => exists_coordinate_translation_1
theorem arithmetic_polynomials_of_nondegenerate : nondegenerate_matrix_conditions → zilber_pink_height_condition_3 → elimination_zilber_pink_height_bound → uniformized_torsion_subgroup := annihilate_creation_prod_of_vanish
theorem exists_dvd_of_polynomial_data : mv_polynomial_growth_condition_1 → polynomial_growth_condition_1 → uniformized_torsion_subgroup → exists_dvd_of_box_dimension := box_divisibility_of_separation
theorem polynomial_comparison_principle_holds : polynomial_comparison_principle_1 := finite_matrix_property_holds_1
theorem vanishing_of_periods_and_matrix : period_coordinate_list → polynomial_comparison_principle_1 → vanishing_of_many_curve_points_2 := fun _ => curve_point_vanishing_of_fiber_hypotheses
theorem abs_val_bound_of_finite_count : nondegenerate_matrix_conditions → continuous_polynomial_condition_36 → mv_polynomial_elimination_property → binary_lie_comparison_property → height_condition → mv_polynomial_growth_condition_1 → multivariate_polynomial_system_condition → exists_dvd_of_box_dimension → F.monomial_parameter_count_condition → exists_small_kernel_vector_3 := integer_ring_criterion_of_saturation
theorem valuation_condition_of_curve_vanishing : nondegenerate_matrix_conditions → period_coordinate_list → exponential_coordinate_list → lie_trace_nondegeneracy → lie_normalizer_reduction_2 → uniformized_torsion_subgroup → card_common_zeros_le_of_not_dvd → polynomial_comparison_principle_1 → vanishing_of_many_curve_points_2 → curve_point_bound_3 := fun _ _ _ => curve_point_bound_of_auxiliary_bounds
theorem intermediate_valuation_of_bounds : nondegenerate_matrix_conditions → polynomial_continuity_condition_17 → lie_normalizer_reduction_2 → exists_general_position_point_in_open → binary_lie_comparison_property → height_condition → uniform_valuative_condition → multivariate_polynomial_system_condition → exists_dvd_of_box_dimension → exists_small_kernel_vector_3 → curve_point_bound_3 → F.monomial_parameter_count_condition → degree_bound_of_mem_box_1 :=
  fun a b c d e f _ => valuation_extension_of_approximation a b c d e f
theorem matrix_valuation_of_finite_count : nondegenerate_matrix_conditions → polynomial_continuity_condition_17 → lie_normalizer_reduction_2 → continuous_polynomial_condition_36 → mv_polynomial_elimination_property → binary_lie_comparison_property → multivariate_polynomial_system_condition → uniformized_torsion_subgroup → exists_dvd_of_box_dimension → vanishing_of_many_curve_points_2 → exists_small_kernel_vector_3 → degree_bound_of_mem_box_1 → F.monomial_parameter_count_condition → exists_small_irreducible_factor_set_1 :=
  fun a b c d e _ => polynomial_reduction_of_finite_count a b c d e
theorem intermediate_polynomial_of_valuation : nondegenerate_matrix_conditions → polynomial_continuity_condition_17 → lie_normalizer_reduction_2 → continuous_polynomial_condition_36 → mv_polynomial_elimination_property → uniformized_torsion_subgroup → card_common_zeros_le_of_not_dvd → vanishing_of_many_curve_points_2 → degree_bound_of_mem_box_1 → curve_critical_locus_bound := polynomial_criterion_of_valuation_bounds
theorem integrality_of_coordinate_lists : period_coordinate_list → exponential_coordinate_list → elimination_zilber_pink_height_bound → uniformized_torsion_subgroup → polynomial_comparison_principle_1 → polynomial_elimination_condition_11 := fun _ _ => polynomial_elimination_of_local_criteria
theorem module_condition_of_curve_vanishing : smoothness_condition → local_approximation_bound → exponential_coordinate_list → polynomial_continuity_condition_17 → lie_normalizer_reduction_2 → small_range_lie_subspace_laws → polynomial_continuity_condition_4 → continuous_polynomial_condition_17 → uniformized_torsion_subgroup → vanishing_of_many_curve_points_2 → exists_small_irreducible_factor_set_1 → curve_critical_locus_bound → polynomial_elimination_condition_11 → unlikely_intersection_height_bound_3 := conj
theorem all (o : AnalyticFaceHypotheses) : AnalyticFaceHypotheses :=
  { o with polynomial_condition_of_nondegenerate := polynomial_condition_of_nondegenerate, arithmetic_polynomials_of_nondegenerate := arithmetic_polynomials_of_nondegenerate, exists_dvd_of_polynomial_data := exists_dvd_of_polynomial_data, polynomial_comparison_principle_holds := polynomial_comparison_principle_holds, vanishing_of_periods_and_matrix := vanishing_of_periods_and_matrix, abs_val_bound_of_finite_count := abs_val_bound_of_finite_count, valuation_condition_of_curve_vanishing := valuation_condition_of_curve_vanishing, intermediate_valuation_of_bounds := intermediate_valuation_of_bounds,
           matrix_valuation_of_finite_count := matrix_valuation_of_finite_count, intermediate_polynomial_of_valuation := intermediate_polynomial_of_valuation, integrality_of_coordinate_lists := integrality_of_coordinate_lists, module_condition_of_curve_vanishing := module_condition_of_curve_vanishing }

end scaled_corrections_mem_valuation_subring
end SiegelGeometry
