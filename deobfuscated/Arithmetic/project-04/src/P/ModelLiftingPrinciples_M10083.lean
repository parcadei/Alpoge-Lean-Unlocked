import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.NumberFieldHeightBoundCondition_M45419

open w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1

structure ModelLiftingPrinciples : Prop where
  analytic_matrix_condition_11 : matrix_analyticity_hypothesis
  real_log_condition : analytic_differential_hypothesis_1
  analytic_measure_law : analytic_map_measure_condition
  structural_condition_22 : initial_hypothesis
  scaled_weight_operator : comparison_hypothesis_7
  polynomial_measure_data : analytic_map_regularity
  differential_data_1 : differential_condition_of_matrix_regularity
  base_condition_9 : local_hypothesis
  number_field_polynomial_data_8 : lifted_complexity_bound
  measure_continuity_data : measure_bound_of_analytic_estimates_1
  real_exp_condition : analytic_derivative_condition_19
  base_condition_8 : analytic_differential_of_matrix_and_derivative
  compatibility_condition : reduction_hypothesis_4
  auxiliary_condition_12 : global_hypothesis
  differential_data_2 : uniqueness_hypothesis
  auxiliary_condition_11 : compatibility_hypothesis_3
  initial_condition_7 : analytic_rank_of_matrix_and_differential
  regularity_condition_1 : structural_condition_12
  continuous_measure_data_1 : ambient_condition
  index_condition_4 : analytic_space_differential_condition
  auxiliary_property : analytic_local_property_of_derivative_bounds
  analytic_differential_condition_63 : analytic_regularity_condition_6
  local_trivialization_of_constant_fibers : BoxMeasureSpace
  exists_real_pair_transform_of_imaginary_part : differential_measure_of_analytic_matrix
  local_condition_3 : extension_hypothesis_2
  polynomial_differential_data : polynomial_bound_of_box_measure
  global_condition_2 : restriction_condition
  pointwise : auxiliary_existence_condition
  base_condition_25 : auxiliary_hypothesis_1
  analytic_polynomial_condition_23 : analytic_section_differentiability_condition
  dual_analytic_derivative_bound : analytic_derivative_bound_condition
  structural_condition_14 : polynomial_elimination_auxiliary_condition
  differential_integrability : analytic_differential_condition_4
  core_condition_17 : analytic_extension_of_differential_exactness
  finite_type_condition_9 : analytic_derivative_condition_93
  idempotent : analytic_extension_condition
  structural_condition_2 : finiteness_hypothesis
  structural_compatibility_1 : finite_reduction_condition
  regular : polynomial_relation_principle
  analytic_condition_4 : analytic_derivative_condition_14
  continuous_differential_data : analytic_differential_condition_16
  compatibility_condition_25 : specialization_principle_2
  continuous_polynomial_data : polynomial_elimination_auxiliary_hypothesis
  theta_table_of_lists : substitution_of_integral_polynomial_tests
  regularity_condition_4 : stability_condition_1
  base_property_1 : existence_hypothesis_1
  exists_chart_for_parameter_fiber : analytic_local_section_of_differentiability
  families : structural_hypothesis
  continuous_measure_data : polynomial_elimination_base_hypothesis
  analytic_integrability : analytic_derivative_condition_38
  analytic_differential_data_5 : uniform_comparison_condition_1
  compatibility_condition_3 : lifting_principle
  integer_polynomial_height_1 : auxiliary_condition_20
  auxiliary_hypothesis_16 : realization_condition
  structural_condition_11 : approximation_condition_2
  extension_condition_4 : comparison_principle_2
  extend : bombieri_lang_height_hypothesis
  initial_condition_9 : bombieri_lang_height_of_differential_data
  base_condition_4 : uniformity_hypothesis_1
  prime_level_bound_of_quaternary_bound : projective_chain_condition
  meromorphic_analytic_data : basic_condition
  comparison_condition_2 : uniform_height_of_differential_bounds
  differential_polynomial_condition_3 : bombieri_lang_height_bound_of_prime_family
  scheme_field_condition : bombieri_lang_condition_5
  ideal_field_condition : bombieri_lang_conjecture_9
  compatibility_condition_12 : galois_restriction_of_bombieri_lang
  core_hypothesis_19 : auxiliary_condition_34
  algebra_condition_5 : bombieri_lang_conjecture_1
  birational : Birational_1
  dominating_transcendence_basis_holds : dominating_transcendence_basis
  auxiliary_condition_41 : base_condition_20
  field_algebra_condition_1 : bombieri_lang_conjecture_2
  polynomial_condition_13 : weighted_frame_bombieri_lang_condition
  initial_condition_6 : reduction_condition
  continuous_polynomial_condition_33 : binary_growth_bound_condition
  polynomial_condition_8 : bombieri_lang_condition_6
  auxiliary_condition_2 : comparison_condition_9
  field_ring_condition_5 : bombieri_lang_uniformity
  auxiliary_condition_26 : approximation_hypothesis
  coherence_condition : descent_condition_2
  closure_condition : independence_condition_1
  exists_supported_symplectic_reduction : number_field_height_bound_condition
  core_compatibility_5 : transfer_condition
  bombieri_lang_reduction_holds : conclusion_condition
  bombieri_lang_height_bound_holds : nonvanishing_condition

theorem dyadic_derivation_of_model_lifting (s : ModelLiftingPrinciples) (h_arg_8964 : projective_image_criterion_nonempty) :
    bombieri_lang_reduction ∧ bombieri_lang_height_bound_1 := by
  have analytic_matrix_condition_11 : matrix_analyticity_hypothesis := s.analytic_matrix_condition_11
  have real_log_condition : analytic_differential_hypothesis_1 := s.real_log_condition
  have analytic_measure_law : analytic_map_measure_condition := s.analytic_measure_law
  have structural_condition_22 : analytic_derivative_condition_16 := s.structural_condition_22 analytic_matrix_condition_11
  have scaled_weight_operator : analytic_function_regularity := s.scaled_weight_operator structural_condition_22
  have polynomial_measure_data : analytic_map_regularity := s.polynomial_measure_data
  have differential_data_1 : analytic_differential_condition_9 := s.differential_data_1 analytic_matrix_condition_11 polynomial_measure_data
  have base_condition_9 : analytic_differential_condition_18 := s.base_condition_9 analytic_matrix_condition_11
  have number_field_polynomial_data_8 : valuation_error_control := s.number_field_polynomial_data_8 analytic_matrix_condition_11 real_log_condition scaled_weight_operator
  have measure_continuity_data : analytic_derivative_bound_5 := s.measure_continuity_data analytic_matrix_condition_11 real_log_condition scaled_weight_operator
  have real_exp_condition : analytic_derivative_condition_19 := s.real_exp_condition
  have base_condition_8 : analytic_map_differential_condition := s.base_condition_8 analytic_matrix_condition_11 real_exp_condition
  have compatibility_condition : differential_data_analytic_condition := s.compatibility_condition analytic_measure_law scaled_weight_operator
  have auxiliary_condition_12 : analytic_extension_property_2 := s.auxiliary_condition_12 analytic_matrix_condition_11 base_condition_8 compatibility_condition
  have differential_data_2 : analytic_regularity_condition_5 := s.differential_data_2 analytic_matrix_condition_11 auxiliary_condition_12
  have auxiliary_condition_11 : analytic_rank_condition_2 := s.auxiliary_condition_11 analytic_matrix_condition_11 analytic_measure_law scaled_weight_operator differential_data_2
  have initial_condition_7 : analytic_rank_property := s.initial_condition_7 analytic_matrix_condition_11 real_log_condition
  have regularity_condition_1 : PrimeFamilyEstimates := s.regularity_condition_1 analytic_matrix_condition_11
  have continuous_measure_data_1 : analytic_derivation_condition := s.continuous_measure_data_1 analytic_matrix_condition_11 analytic_measure_law structural_condition_22 regularity_condition_1 auxiliary_condition_11 initial_condition_7
  have index_condition_4 : analytic_space_differential_condition := s.index_condition_4
  have auxiliary_property : analytic_local_property := s.auxiliary_property analytic_matrix_condition_11 analytic_measure_law structural_condition_22 scaled_weight_operator differential_data_1 base_condition_9
    number_field_polynomial_data_8 measure_continuity_data continuous_measure_data_1 index_condition_4
  have analytic_differential_condition_63 : analytic_regularity_condition_6 := s.analytic_differential_condition_63
  have local_trivialization_of_constant_fibers : BoxMeasureSpace := s.local_trivialization_of_constant_fibers
  have exists_real_pair_transform_of_imaginary_part : differential_measure_condition_7 := s.exists_real_pair_transform_of_imaginary_part analytic_matrix_condition_11
  have local_condition_3 : differential_measure_condition_2 := s.local_condition_3 analytic_matrix_condition_11 analytic_measure_law structural_condition_22 auxiliary_condition_11 local_trivialization_of_constant_fibers
    exists_real_pair_transform_of_imaginary_part
  have polynomial_differential_data : differential_measure_predicate := s.polynomial_differential_data analytic_measure_law local_trivialization_of_constant_fibers
  have global_condition_2 : differential_measure_bound_1 := s.global_condition_2 base_condition_9 auxiliary_property analytic_differential_condition_63 local_trivialization_of_constant_fibers
    local_condition_3
  have pointwise : analytic_measure_condition := s.pointwise analytic_measure_law local_trivialization_of_constant_fibers
  have base_condition_25 : differential_measure_condition_8 := s.base_condition_25 global_condition_2 pointwise polynomial_differential_data
  have analytic_polynomial_condition_23 : analytic_section_differentiability_condition := s.analytic_polynomial_condition_23
  have dual_analytic_derivative_bound : local_section_derivative_bound := s.dual_analytic_derivative_bound analytic_matrix_condition_11 regularity_condition_1 analytic_polynomial_condition_23
  have structural_condition_14 : DifferentialExactnessHypotheses := s.structural_condition_14 analytic_matrix_condition_11 real_log_condition regularity_condition_1 analytic_polynomial_condition_23
  have differential_integrability : analytic_differential_condition_4 := s.differential_integrability
  have core_condition_17 : curve_bound_dilation_estimate := s.core_condition_17 regularity_condition_1 structural_condition_14
  have finite_type_condition_9 : analytic_derivative_condition_93 := s.finite_type_condition_9
  have idempotent : analytic_extension_condition := s.idempotent
  have structural_condition_2 : local_section_analytic_differential_condition := s.structural_condition_2 analytic_polynomial_condition_23 finite_type_condition_9 idempotent
  have structural_compatibility_1 : bounded_analytic_curve_approximation := s.structural_compatibility_1 analytic_measure_law regularity_condition_1 analytic_polynomial_condition_23 structural_condition_14 differential_integrability core_condition_17
    structural_condition_2
  have regular : Regular_1 := s.regular regularity_condition_1 differential_integrability core_condition_17
  have analytic_condition_4 : analytic_derivative_condition_14 := s.analytic_condition_4
  have continuous_differential_data : analytic_differential_condition_16 := s.continuous_differential_data
  have compatibility_condition_25 : local_section_analytic_derivative_condition_1 := s.compatibility_condition_25 real_log_condition analytic_polynomial_condition_23 analytic_condition_4
  have continuous_polynomial_data : bombieri_lang_height_condition_3 := s.continuous_polynomial_data regularity_condition_1 analytic_polynomial_condition_23 structural_condition_14
  have theta_table_of_lists : The_100 := s.theta_table_of_lists regularity_condition_1 analytic_polynomial_condition_23 structural_condition_14
  have regularity_condition_4 : analytic_derivative_condition_65 := s.regularity_condition_4 analytic_matrix_condition_11 regularity_condition_1
  have base_property_1 : unit_ball_integral_sum_bound := s.base_property_1 analytic_matrix_condition_11 real_log_condition regularity_condition_1 analytic_polynomial_condition_23 structural_condition_14 continuous_differential_data theta_table_of_lists
    regularity_condition_4
  have exists_chart_for_parameter_fiber : AnalyticLocalSection := s.exists_chart_for_parameter_fiber analytic_polynomial_condition_23
  have families : local_section_analytic_derivative_condition := s.families analytic_polynomial_condition_23 exists_chart_for_parameter_fiber
  have continuous_measure_data : circle_average_variation_bound := s.continuous_measure_data real_log_condition regularity_condition_1 analytic_polynomial_condition_23 structural_condition_14
    exists_chart_for_parameter_fiber
  have analytic_integrability : analytic_derivative_condition_38 := s.analytic_integrability
  have analytic_differential_data_5 : complex_differentiability_condition := s.analytic_differential_data_5 analytic_matrix_condition_11 real_log_condition regularity_condition_1 analytic_condition_4
  have compatibility_condition_3 : analytic_parametrization_condition := s.compatibility_condition_3 analytic_matrix_condition_11 real_log_condition regularity_condition_1 analytic_polynomial_condition_23 structural_condition_14
    compatibility_condition_25 base_property_1 families continuous_measure_data analytic_integrability analytic_differential_data_5
  have integer_polynomial_height_1 : analytic_pointwise_lower_bound := s.integer_polynomial_height_1 regularity_condition_1 core_condition_17 structural_condition_2 structural_compatibility_1 regular compatibility_condition_3
  have auxiliary_hypothesis_16 : generic_point_bombieri_lang_height_bound := s.auxiliary_hypothesis_16 analytic_matrix_condition_11 regularity_condition_1 analytic_polynomial_condition_23
  have structural_condition_11 : exists_common_minorant_with_error := s.structural_condition_11 analytic_matrix_condition_11 regularity_condition_1 analytic_polynomial_condition_23 structural_condition_14 continuous_polynomial_data auxiliary_hypothesis_16
  have extension_condition_4 : bombieri_lang_height_condition_10 := s.extension_condition_4 analytic_matrix_condition_11 regularity_condition_1 analytic_polynomial_condition_23 structural_condition_14 continuous_polynomial_data structural_condition_11
  have extend : bombieri_lang_height_hypothesis := s.extend
  have initial_condition_9 : local_analytic_weight_condition := s.initial_condition_9 analytic_matrix_condition_11 regularity_condition_1 analytic_polynomial_condition_23 structural_condition_14 continuous_polynomial_data extension_condition_4
    extend
  have base_condition_4 : Brody_1 := s.base_condition_4 analytic_matrix_condition_11 analytic_measure_law regularity_condition_1 analytic_condition_4
  have prime_level_bound_of_quaternary_bound : local_height_control := s.prime_level_bound_of_quaternary_bound regularity_condition_1 base_condition_4
  have meromorphic_analytic_data : integer_parameter_of_product_ne_zero := s.meromorphic_analytic_data analytic_matrix_condition_11 real_log_condition regularity_condition_1 analytic_polynomial_condition_23
  have comparison_condition_2 : exists_regular_weight_log_bound := s.comparison_condition_2 analytic_measure_law regularity_condition_1 local_trivialization_of_constant_fibers dual_analytic_derivative_bound continuous_polynomial_data
    integer_polynomial_height_1 initial_condition_9
  have differential_polynomial_condition_3 : local_curve_derivative_bound_on_cone := s.differential_polynomial_condition_3 regularity_condition_1 analytic_polynomial_condition_23
  have scheme_field_condition : bombieri_lang_condition_5 := s.scheme_field_condition
  have ideal_field_condition : bombieri_lang_conjecture_9 := s.ideal_field_condition
  have compatibility_condition_12 : galois_restriction_witness_of_composition := s.compatibility_condition_12 ideal_field_condition
  have core_hypothesis_19 : SmoothSeparatedModel := s.core_hypothesis_19 scheme_field_condition compatibility_condition_12
  have algebra_condition_5 : bombieri_lang_conjecture_1 := s.algebra_condition_5
  have birational : Birational_1 := s.birational
  have dominating_transcendence_basis_holds : dominating_transcendence_basis := s.dominating_transcendence_basis_holds
  have auxiliary_condition_41 : relative_bombieri_lang_conjecture := s.auxiliary_condition_41 dominating_transcendence_basis_holds
  have field_algebra_condition_1 : bombieri_lang_conjecture_2 := s.field_algebra_condition_1
  have polynomial_condition_13 : weighted_frame_bombieri_lang_condition := s.polynomial_condition_13
  have initial_condition_6 : bombieri_lang_conjecture_5 := s.initial_condition_6 polynomial_condition_13
  have continuous_polynomial_condition_33 : binary_growth_bound_condition := s.continuous_polynomial_condition_33
  have polynomial_condition_8 : bombieri_lang_condition_6 := s.polynomial_condition_8
  have auxiliary_condition_2 : bombieri_lang_condition_7 := s.auxiliary_condition_2 local_trivialization_of_constant_fibers
  have field_ring_condition_5 : bombieri_lang_uniformity := s.field_ring_condition_5
  have auxiliary_condition_26 : weighted_frame_bombieri_lang_conjecture := s.auxiliary_condition_26 field_ring_condition_5
  have coherence_condition : exists_cone_specialization_preserving_nonzero := s.coherence_condition regularity_condition_1 local_trivialization_of_constant_fibers continuous_polynomial_condition_33 polynomial_condition_8
    auxiliary_condition_2
  have closure_condition : exceptional_height_condition := s.closure_condition auxiliary_condition_2 meromorphic_analytic_data
  have exists_supported_symplectic_reduction : polynomial_relation_condition_1 := s.exists_supported_symplectic_reduction auxiliary_condition_26
  have core_compatibility_5 : extension_degree_of_local_analytic_growth := s.core_compatibility_5 auxiliary_condition_41 field_algebra_condition_1
    initial_condition_6 coherence_condition closure_condition exists_supported_symplectic_reduction comparison_condition_2 base_condition_25
  have bombieri_lang_reduction_holds : bombieri_lang_reduction := s.bombieri_lang_reduction_holds h_arg_8964 core_hypothesis_19
    algebra_condition_5 birational prime_level_bound_of_quaternary_bound core_compatibility_5
  have bombieri_lang_height_bound_holds : bombieri_lang_height_bound_1 := s.bombieri_lang_height_bound_holds h_arg_8964 core_hypothesis_19 algebra_condition_5
    birational differential_polynomial_condition_3 core_compatibility_5
  exact ⟨bombieri_lang_reduction_holds, bombieri_lang_height_bound_holds⟩

end w_arith.Hyperbolic_1
