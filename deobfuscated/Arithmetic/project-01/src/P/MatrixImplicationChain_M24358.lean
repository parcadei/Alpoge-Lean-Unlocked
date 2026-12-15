import P.EquivariantCoordinateAlgebra_M96394

namespace SiegelGeometry.finite_place_chordal_distance_properties

structure MatrixImplicationChain : Prop where
  hA1 : MatrixSubmoduleGeometry.uniform_lie_comparison
  hA2 : MatrixSubmoduleGeometry.binary_lie_comparison_property
  complex_derivative_eq : MatrixSubmoduleGeometry.binary_lie_comparison_property → MatrixSubmoduleGeometry.root_pairing_trichotomy_2
  matrix_differential_eq : MatrixSubmoduleGeometry.derivative_independence
  matrix_submodule_law : MatrixSubmoduleGeometry.derivative_independence → MatrixSubmoduleGeometry.differential_independence_3
  hB1 : MatrixSubmoduleGeometry.vector_submodule_of_matrix
  submodule_independence : MatrixSubmoduleGeometry.differential_field_condition_11
  finite_module_eq : MatrixSubmoduleGeometry.block_matrix_data
  finsupp_identity : MatrixSubmoduleGeometry.coordinate_norm_bound_1
  matrix_submodule_bound : MatrixSubmoduleGeometry.vector_submodule_of_matrix → MatrixSubmoduleGeometry.differential_field_condition_11 → MatrixSubmoduleGeometry.block_matrix_data → MatrixSubmoduleGeometry.coordinate_norm_bound_1 → MatrixSubmoduleGeometry.differential_field_condition_1
  analytic_geometry : MatrixSubmoduleGeometry.uniformized_torsion_subgroup
  integral_finset : MatrixSubmoduleGeometry.exists_dvd_of_box_dimension
  submodule_geometry_condition : MatrixSubmoduleGeometry.uniform_lie_comparison → MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws
  analytic_continuity_24 : MatrixSubmoduleGeometry.uniformized_torsion_subgroup → MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws → MatrixSubmoduleGeometry.differential_extension_condition_2
  residue_submodule_spec_1 : MatrixSubmoduleGeometry.differential_subfield_condition
  finite_group_eq : MatrixSubmoduleGeometry.uniform_lie_comparison → MatrixSubmoduleGeometry.root_pairing_trichotomy_2 → MatrixSubmoduleGeometry.differential_field_condition_1 → MatrixSubmoduleGeometry.exists_dvd_of_box_dimension → MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws → MatrixSubmoduleGeometry.differential_extension_condition_2 → MatrixSubmoduleGeometry.differential_subfield_condition → MatrixSubmoduleGeometry.card_common_zeros_le_of_not_dvd
  matrix_geometry_identity : MatrixSubmoduleGeometry.vanishing_of_many_curve_points_2
  submodule_geometry_eq : MatrixSubmoduleGeometry.uniform_lie_comparison → MatrixSubmoduleGeometry.differential_independence_3 → MatrixSubmoduleGeometry.exists_small_kernel_vector_3
  submodule_geometry : MatrixSubmoduleGeometry.uniform_lie_comparison → MatrixSubmoduleGeometry.curve_point_bound_3
  finite_geometry_identity : MatrixSubmoduleGeometry.uniform_lie_comparison → MatrixSubmoduleGeometry.card_common_zeros_le_of_not_dvd → MatrixSubmoduleGeometry.vanishing_of_many_curve_points_2 → MatrixSubmoduleGeometry.exists_small_kernel_vector_3 → MatrixSubmoduleGeometry.curve_point_bound_3 → MatrixSubmoduleGeometry.differential_field_condition_16
  hD0 : MatrixSubmoduleGeometry.uniform_lie_comparison → MatrixSubmoduleGeometry.padic_field_derivation
  matrix_geometry_eq : MatrixSubmoduleGeometry.number_field_extension_property
  matrix_submodule_geometry : MatrixSubmoduleGeometry.intermediate_field_property_2
  hR1 : MatrixSubmoduleGeometry.maximal_valuation_difference
  map_zeta_ratio : MatrixSubmoduleGeometry.rational_matrix_subspace_power_bounds
  hZ2 : MatrixSubmoduleGeometry.maximal_valuation_difference → MatrixSubmoduleGeometry.rational_matrix_subspace_power_bounds → MatrixSubmoduleGeometry.polynomial_identity_property_1
  hK0 : MatrixSubmoduleGeometry.maximal_valuation_difference → MatrixSubmoduleGeometry.matrix_submodule
  submodule_integer_eq : MatrixSubmoduleGeometry.number_field_subextension_property_1
  number_field_polynomial_4 : MatrixSubmoduleGeometry.decode_assignment
  double_block_equiv_1 : MatrixSubmoduleGeometry.intermediate_field_property_2 → MatrixSubmoduleGeometry.maximal_valuation_difference → MatrixSubmoduleGeometry.double_block_equiv
  specialize_rename_eq_aeval : MatrixSubmoduleGeometry.differential_field_condition_16 → MatrixSubmoduleGeometry.intermediate_field_property_2 → MatrixSubmoduleGeometry.indexed_polynomial_row
  submodule_criterion_eq : MatrixSubmoduleGeometry.intermediate_field_property_2 → MatrixSubmoduleGeometry.maximal_valuation_difference → MatrixSubmoduleGeometry.decode_assignment → MatrixSubmoduleGeometry.finitary_prime_condition
  submodule_criterion : MatrixSubmoduleGeometry.uniformized_torsion_subgroup → MatrixSubmoduleGeometry.rational_matrix_subspace_power_bounds → MatrixSubmoduleGeometry.polynomial_identity_property_1 → MatrixSubmoduleGeometry.number_field_subextension_property_1 → MatrixSubmoduleGeometry.double_block_equiv → MatrixSubmoduleGeometry.indexed_polynomial_row → MatrixSubmoduleGeometry.finitary_prime_condition → MatrixSubmoduleGeometry.integral_polynomial_hypothesis
  hF0 : MatrixSubmoduleGeometry.fixed_subfield
  dimension_eq : MatrixSubmoduleGeometry.exists_dvd_of_box_dimension → MatrixSubmoduleGeometry.constraint_indicator_product
  dimension_eq_1 : MatrixSubmoduleGeometry.exists_dvd_of_box_dimension → MatrixSubmoduleGeometry.joint_observable_filtration
  hD1 : coefficientNorm_1 → ad_on_lower_blocks
  finite_index_identity_1 : coefficientNorm_1 → absolute_value_hypothesis → ad_on_lower_blocks → integral_extension_condition_3
  analytic_norm_bound_eq : real_regularity_at
  continuous_matrix_eq : absolute_value_hypothesis → unlikely_intersection_height_bound_2 → height_condition → integral_extension_condition_3 → MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws → extend_with_witnesses
  differential_eq : coefficientNorm_1 → elimination_zilber_pink_height_bound → MatrixSubmoduleGeometry.fixed_subfield → weierstrass_series_ideal
  lift_compatibility_1 : lie_normalizer_reduction_2 → unlikely_intersection_height_bound_3 → integral_extension_condition_3 → assemble_complex_blocks
  integral_extension_eq : nondegenerate_matrix_conditions → continuous_polynomial_condition_36 → level_subgroup
  real_log_identity : binary_relation_polynomials → MatrixSubmoduleGeometry.joint_observable_filtration → bounded_integral_relation_of_rational
  intermediate_field_integrality_33 : lie_trace_nondegeneracy → unlikely_intersection_height_bound → MatrixSubmoduleGeometry.rational_matrix_subspace_power_bounds → valuation_normalization_condition
  polynomial_matrix_identity_2 : coefficientNorm_1 → period_coordinate_list → exponential_coordinate_list → lie_trace_nondegeneracy → polynomial_continuity_condition_17 → lie_normalizer_reduction_2 → small_range_lie_subspace_laws → coordinate_algebra_intermediate_integrality
  polynomial_matrix_identity : exponential_coordinate_list → small_range_lie_subspace_laws → integral_extension_condition_3 → MatrixSubmoduleGeometry.polynomial_identity_property_1 → valuation_normalization_condition → coordinate_algebra_intermediate_integrality → divisor_count_cube_bound_1
  pol_110 : coefficientNorm_1 → period_coordinate_list → lie_trace_nondegeneracy → mv_polynomial_continuity_condition → PadicLieComparison → continuous_polynomial_bound → polynomial_continuity_condition_17 → adjoint_mem_and_neg_eigenvalue
  hK1 : coordinate_field
  polynomial_relation_iff : nondegenerate_matrix_conditions → period_coordinate_list → lie_trace_nondegeneracy → lie_normalizer_reduction_2 → continuous_polynomial_condition_36 → elimination_zilber_pink_height_bound → unlikely_intersection_height_bound_3 → MatrixSubmoduleGeometry.matrix_submodule → coordinate_field → adjoint_translation_formula
  finite_family_condition_37 : coefficientNorm_1 → nondegenerate_matrix_conditions → period_coordinate_list → lie_trace_nondegeneracy → coordinate_degree_condition → TypeARootRelations → binary_relation_polynomials → obs_100 → multivariate_relation_bound_1 → analytic_subfield_condition_6
  continuous_matrix_eq_1 : coefficientNorm_1 → period_coordinate_list → exponential_coordinate_list → polynomial_continuity_condition_17 → small_range_lie_subspace_laws → analytic_subfield_condition_1
  combined_bound_eq : coefficientNorm_1 → nondegenerate_matrix_conditions → period_coordinate_list → exponential_coordinate_list → lie_trace_nondegeneracy → polynomial_continuity_condition_17 → lie_normalizer_reduction_2 → continuous_polynomial_condition_36 → binary_relation_polynomials → obs_100 → unlikely_intersection_height_bound → integral_extension_condition_3 → MatrixSubmoduleGeometry.polynomial_identity_property_1 → valuation_normalization_condition → analytic_subfield_condition_6 → analytic_subfield_condition_1 → AdjointGeneratingTriple
  integral_base_eq : nondegenerate_matrix_conditions → integral_extension_condition_3 → MatrixSubmoduleGeometry.constraint_indicator_product → multivariate_polynomial_condition_29
  continuous_matrix_eq_2 : coefficientNorm_1 → exponential_coordinate_list → lie_normalizer_reduction_2 → finite_prime_condition
  matrix_submodule_eq : valuation_reduction_principle → nondegenerate_matrix_conditions → exponential_coordinate_list → polynomial_continuity_condition_17 → small_range_lie_subspace_laws → continuous_polynomial_condition_36 → MatrixSubmoduleGeometry.polynomial_identity_property_1 → level_subgroup → valuation_normalization_condition → prime_local_pairing_lower_bounds
  rational_field_compatibility : valuation_esymm_at_threshold_card
  matrix_submodule_eq_1 : theta_system_admissibility_criterion
  matrix_submodule_aux_eq : analytic_vanishing_condition
  hCX : theta_field_of_admissible_even_system

structure Frame : Prop where
  coefficient_norm_4 : coefficientNorm_1
  hL2 : nondegenerate_matrix_conditions
  period_coordinates_2 : period_coordinate_list
  exponential_coordinates : exponential_coordinate_list
  trace_nondegenerate : lie_trace_nondegeneracy
  matrix_polynomial_data_1 : mv_polynomial_continuity_condition
  padic_lie_comparison_2 : PadicLieComparison
  matrix_submodule_data_1 : continuous_polynomial_bound
  polynomial_continuity_10 : polynomial_continuity_condition_17
  normalizer_reduction_1 : lie_normalizer_reduction_2
  polynomial_matrix_data_4 : small_range_lie_subspace_laws
  group_module_condition_3 : continuous_polynomial_condition_36
  hS1 : coordinate_degree_condition
  root_relations : TypeARootRelations
  integral_polynomial_data_1 : binary_relation_polynomials
  polynomial_field_data : obs_100
  valuation_extension_6 : multivariate_relation_bound_1
  intermediate_field_differential_1 : unlikely_intersection_height_bound
  absolute_value_compatibility_15 : absolute_value_hypothesis
  valuation_reduction_2 : valuation_reduction_principle
  intermediate_field_differential : unlikely_intersection_height_bound_2
  differential_field_condition_13 : elimination_zilber_pink_height_bound
  ring_condition_5 : height_condition
  module_condition_2 : unlikely_intersection_height_bound_3

theorem polynomial_matrix_induction_step (h : MatrixImplicationChain) (f : Frame) : is_admissible_theta_system ∧ even_theta_relations_condition_4 ∧ (weighted_degree_sequence_condition → theta_relations_field_condition) := by
  obtain ⟨h_arg_3179, h_arg_2067, h_arg_6383, h_arg_6828, h_arg_7055, h_arg_3489, h_arg_12283, h_arg_418, h_arg_8654, h_arg_4983, h_arg_2427, h_arg_3776, h_arg_9576, h_arg_10221, h_arg_6824, h_arg_569, h_arg_10066, h_arg_14054, h_arg_7440, valuation_reduction_principle_holds, h_arg_395, h_arg_356, h_arg_13298, h_arg_14247⟩ := f
  have h_loc_9759 := h.hA1
  have h_loc_7971 := h.hA2
  have h_loc_16551 := h.complex_derivative_eq h_loc_7971
  have h_loc_18563 := h.matrix_differential_eq
  have h_loc_19947 := h.matrix_submodule_law h_loc_18563
  have h_loc_16159 := h.hB1
  have h_loc_2662 := h.submodule_independence
  have h_loc_15858 := h.finite_module_eq
  have h_loc_12844 := h.finsupp_identity
  have h_loc_15510 := h.matrix_submodule_bound h_loc_16159 h_loc_2662 h_loc_15858 h_loc_12844
  have h_loc_8804 := h.analytic_geometry
  have h_loc_8412 := h.integral_finset
  have h_loc_15350 := h.submodule_geometry_condition h_loc_9759
  have h_loc_16569 := h.analytic_continuity_24 h_loc_8804 h_loc_15350
  have h_loc_24310 := h.residue_submodule_spec_1
  have h_loc_15 := h.finite_group_eq h_loc_9759 h_loc_16551 h_loc_15510 h_loc_8412 h_loc_15350 h_loc_16569 h_loc_24310
  have h_loc_3315 := h.matrix_geometry_identity
  have h_loc_23585 := h.submodule_geometry_eq h_loc_9759 h_loc_19947
  have h_loc_10423 := h.submodule_geometry h_loc_9759
  have h_loc_17917 := h.finite_geometry_identity h_loc_9759 h_loc_15 h_loc_3315 h_loc_23585 h_loc_10423
  have h_loc_9623 := h.hD0 h_loc_9759
  have h_loc_11457 := h.matrix_geometry_eq
  have h_loc_16912 := h.matrix_submodule_geometry
  have h_loc_520 := h.hR1
  have h_loc_12769 := h.map_zeta_ratio
  have h_loc_12576 := h.hZ2 h_loc_520 h_loc_12769
  have h_loc_10366 := h.hK0 h_loc_520
  have h_loc_23021 := h.submodule_integer_eq
  have h_loc_14771 := h.number_field_polynomial_4
  have h_loc_5151 := h.double_block_equiv_1 h_loc_16912 h_loc_520
  have h_loc_15773 := h.specialize_rename_eq_aeval h_loc_17917 h_loc_16912
  have h_loc_1585 := h.submodule_criterion_eq h_loc_16912 h_loc_520 h_loc_14771
  have h_loc_15392 := h.submodule_criterion h_loc_8804 h_loc_12769 h_loc_12576 h_loc_23021 h_loc_5151 h_loc_15773 h_loc_1585
  have h_loc_5957 := h.hF0
  have h_loc_9002 := h.dimension_eq h_loc_8412
  have h_loc_7301 := h.dimension_eq_1 h_loc_8412
  have h_loc_13116 := h.hD1 h_arg_3179
  have h_loc_11726 := h.finite_index_identity_1 h_arg_3179 h_arg_7440 h_loc_13116
  have h_loc_4626 := h.analytic_norm_bound_eq
  have h_loc_18867 := h.continuous_matrix_eq h_arg_7440 h_arg_395 h_arg_13298 h_loc_11726 h_loc_15350
  have h_loc_13025 := h.differential_eq h_arg_3179 h_arg_356 h_loc_5957
  have h_loc_13992 := h.lift_compatibility_1 h_arg_4983 h_arg_14247 h_loc_11726
  have h_loc_7994 := h.integral_extension_eq h_arg_2067 h_arg_3776
  have h_loc_6668 := h.real_log_identity h_arg_6824 h_loc_7301
  have h_loc_23049 := h.intermediate_field_integrality_33 h_arg_7055 h_arg_14054 h_loc_12769
  have h_loc_3116 := h.polynomial_matrix_identity_2 h_arg_3179 h_arg_6383 h_arg_6828 h_arg_7055 h_arg_8654 h_arg_4983 h_arg_2427
  have h_loc_22836 := h.polynomial_matrix_identity h_arg_6828 h_arg_2427 h_loc_11726 h_loc_12576 h_loc_23049 h_loc_3116
  have h_loc_4588 := h.pol_110 h_arg_3179 h_arg_6383 h_arg_7055 h_arg_3489 h_arg_12283 h_arg_418 h_arg_8654
  have h_loc_1295 := h.hK1
  have h_loc_17264 := h.polynomial_relation_iff h_arg_2067 h_arg_6383 h_arg_7055 h_arg_4983 h_arg_3776 h_arg_356 h_arg_14247 h_loc_10366 h_loc_1295
  have h_loc_12133 := h.finite_family_condition_37 h_arg_3179 h_arg_2067 h_arg_6383 h_arg_7055 h_arg_9576 h_arg_10221 h_arg_6824 h_arg_569 h_arg_10066
  have h_loc_19478 := h.continuous_matrix_eq_1 h_arg_3179 h_arg_6383 h_arg_6828 h_arg_8654 h_arg_2427
  have h_loc_1254 := h.combined_bound_eq h_arg_3179 h_arg_2067 h_arg_6383 h_arg_6828 h_arg_7055 h_arg_8654 h_arg_4983 h_arg_3776 h_arg_6824 h_arg_569 h_arg_14054 h_loc_11726 h_loc_12576 h_loc_23049 h_loc_12133 h_loc_19478
  have h_loc_3006 := h.integral_base_eq h_arg_2067 h_loc_11726 h_loc_9002
  have h_loc_8501 := h.continuous_matrix_eq_2 h_arg_3179 h_arg_6828 h_arg_4983
  have h_loc_24958 := h.matrix_submodule_eq valuation_reduction_principle_holds h_arg_2067 h_arg_6828 h_arg_8654 h_arg_2427 h_arg_3776 h_loc_12576 h_loc_7994 h_loc_23049
  have h_loc_22947 := h.rational_field_compatibility
  have e := h.matrix_submodule_eq_1 h_arg_7440 valuation_reduction_principle_holds h_arg_2067 h_arg_7055 h_arg_4983 h_loc_11726 h_loc_4626 h_loc_9623 h_loc_11457 h_loc_15392 h_loc_18867 h_loc_13025 h_loc_13992 h_loc_7994 h_loc_6668 h_loc_3116 h_loc_22836
  have t := h.matrix_submodule_aux_eq h_arg_7440 valuation_reduction_principle_holds h_arg_2067 h_arg_3776 h_arg_14054 h_loc_18867 h_loc_7994 h_loc_4588 h_loc_17264 h_loc_1254 h_loc_3006 h_loc_8501 h_loc_24958
  exact ⟨e, t, h.hCX h_loc_3116 h_loc_22947 e t⟩

end SiegelGeometry.finite_place_chordal_distance_properties
