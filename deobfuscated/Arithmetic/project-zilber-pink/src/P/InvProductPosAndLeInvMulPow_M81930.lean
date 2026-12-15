import P.CorrespondenceGrowthConditions_M22197
import P.SeparationCriterionOfFieldMatrices_M99297

set_option autoImplicit false

namespace differentiable_function_integral_estimate.J
open SiegelGeometry BasicData

theorem inv_product_pos_and_le_inv_mul_pow (n : is_admissible_matrix.galois_equivariant_correspondence_growth.lattice_spanning_of_ratio_criterion) (e : finite_polynomial_family_for_frames) : square_corner_number_field_condition := number_field_condition_of_orbit_comparison n (by norm_num)
  (is_admissible_matrix.AnalyticFieldExtensions.separation_criterion_of_field_matrices (dependence_and_separation_of_paired_core ⟨⟩) (analytic_condition_of_paired_core_1 ⟨⟩) (complex_real_of_core ⟨⟩) (admissible_forms_of_paired_core ⟨⟩) (analytic_finiteness_of_paired_core ⟨⟩)
    (admissible_forms_extension ⟨⟩) (PairedCoreConstructions.scaled_corrections_mem_of_paired_core ⟨⟩) (scalar_extension_matrix_of_core ⟨⟩) (scalar_extension_arithmetic_condition ⟨⟩) (weighted_degree_sequence_condition.I.norm_bound_of_valuation_condition
    (PairedCoreConstructions.scaled_corrections_mem_of_paired_core ⟨⟩) (scalar_extension_field_of_core ⟨⟩)) (weighted_degree_sequence_condition.constraint_indicator_product.polynomial_condition_of_continuity_2 (finite_chordal_distance_of_core ⟨⟩) (scalar_extension_arithmetic_condition ⟨⟩) (differential_continuity_of_paired_core ⟨⟩))
    (intermediate_valuation_bound_of_paired_core ⟨⟩) (chordal_distance_level_subgroup ⟨⟩) (finite_place_chordal_distance_properties.polynomial_matrix_module_theorem) (joint_observable_filtration_of_paired_core ⟨⟩) (exists_dvd_of_box_dimension_1 ⟨⟩) (is_admissible_matrix.MultivariatePolynomialRelations.exists_block_matrix_of_scale_conditions (valuation_growth_of_paired_core ⟨⟩)
    (complex_matrix_identities ⟨⟩) (complex_matrix_hypotheses_of_core ⟨⟩)) (continuation_of_paired_core_1 ⟨⟩) number_field_polynomial_spec_2 PolynomialMatrix_4.J.mem_witness_subsets_iff e number_field_of_system_bounds)

end differentiable_function_integral_estimate.J
