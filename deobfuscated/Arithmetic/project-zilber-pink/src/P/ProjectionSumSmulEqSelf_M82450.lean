import P.PairedCoreHypotheses_M18220
import P.NormalLevelIterationBound_M61420

set_option autoImplicit false
namespace PolynomialMatrix_4
open PairedCoreConstructions

theorem projection_sum_smul_eq_self : ThetaLevelHypotheses :=
  ⟨nondegenerate_matrix_conditions_of_core ⟨⟩, lie_trace_nondegeneracy_of_paired_core ⟨⟩, polynomial_continuity_of_core_1 ⟨⟩, mv_polynomial_matrix_of_core ⟨⟩, group_condition_of_paired ⟨⟩, integer_condition_of_paired_core_1 ⟨⟩,
   unlikely_intersection_height_bound_1 ⟨⟩, binary_map_property_of_paired_core ⟨⟩, siegel_differentiability_of_paired_core ⟨⟩, siegel_field_condition_of_core ⟨⟩, complex_norm_condition_of_paired_core ⟨⟩, finite_field_condition_of_paired_core_2 ⟨⟩,
   prime_level_of_paired_core ⟨⟩, siegel_finiteness_of_paired_core ⟨⟩, exists_symplectic_shift_of_paired_core ⟨⟩, binary_polynomial_of_paired_core ⟨⟩, chordal_distance_properties_of_core ⟨⟩, admissible_complex_tuple_of_core ⟨⟩,
   siegel_condition_of_paired_core ⟨⟩, siegel_condition_of_paired_core_1 ⟨⟩, uniform_valuative_of_paired_core ⟨⟩, siegel_polynomial_atlas ⟨⟩, adjoint_translation_of_paired_core_2 ⟨⟩, adjoint_generating_triple_of_paired_core_1 ⟨⟩,
   polynomial_condition_of_paired_core_1 ⟨⟩, padic_isometric_action_of_paired_core ⟨⟩⟩
theorem projective_image_growth : projective_image_growth_condition_1 := valuation_comparison_of_linear_forms projection_sum_smul_eq_self
theorem exists_uniform_eventual_bound : Uniform_1 := valuation_descent_of_reduction projection_sum_smul_eq_self (valuation_reduction_of_paired_core ⟨⟩) (unlikely_intersection_height_bound_of_paired_core ⟨⟩) (admissible_forms_of_paired_core_2 ⟨⟩) (theta_field_of_paired_core_1 ⟨⟩)

end PolynomialMatrix_4
