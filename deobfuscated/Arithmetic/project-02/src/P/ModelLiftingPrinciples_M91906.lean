import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.PolynomialRelationCondition_M53518

namespace w_arith.Hyperbolic_1.Log_1

def bombieri_lang_height_of_conjecture : Prop := bombieri_lang_conjecture_9 → bombieri_lang_height_statement

def resolution_condition_2 : Prop := height_growth_condition → ideal_character_condition → bombieri_lang_condition_5 → bombieri_lang_height_statement → valuation_subalgebra_condition

def basic_compatibility_condition : Prop := analytic_section_differentiability_condition → bombieri_lang_conjecture_1 → height_comparison_condition → homogeneous_expansion_after_coordinate_mul → bombieri_lang_differential_statement

def uniform_bombieri_lang_of_dominating_basis : Prop := dominating_transcendence_basis → bombieri_lang_uniform_statement

def descent_condition_2 : Prop := PrimeFamilyEstimates → analytic_section_differentiability_condition → BoxMeasureSpace → binary_growth_bound_condition → bombieri_lang_condition_6 →
    bombieri_lang_condition_7 → exists_cone_specialization_preserving_nonzero

def independence_condition_1 : Prop := bombieri_lang_condition_7 → integer_parameter_of_product_ne_zero → exceptional_height_condition

def number_field_height_bound_condition : Prop := weighted_frame_bombieri_lang_conjecture → polynomial_relation_condition_1

def abstract_relation_condition : Prop := bombieri_lang_conjecture_5 → differential_measure_condition_8 → exists_regular_weight_log_bound → exists_cone_specialization_preserving_nonzero →
    exceptional_height_condition → polynomial_relation_condition_1 → weighted_frame_polynomial_existence

def nonvanishing_condition : Prop := local_height_control → valuation_subalgebra_condition → bombieri_lang_differential_statement → bombieri_lang_uniform_statement → weighted_frame_polynomial_existence →
    bombieri_lang_height_bound_1

def auxiliary_comparison_condition_1 : Prop := polynomial_relation_bombieri_lang_condition → bombieri_lang_condition → bombieri_lang_height_bound_1 → height_filtration_condition

structure SmoothCenterResolutionWithNormalizedGap : Prop where
  regularity_condition_1 : PrimeFamilyEstimates
  analytic_polynomial_condition_23 : analytic_section_differentiability_condition
  analytic_matrix_condition_11 : matrix_analyticity_hypothesis
  real_log_condition : analytic_differential_hypothesis_1
  finite_type_condition_9 : analytic_derivative_condition_93
  idempotent : analytic_extension_condition
  analytic_measure_law : analytic_map_measure_condition
  differential_integrability : analytic_differential_condition_4
  continuous_differential_data : analytic_differential_condition_16
  regularity_condition_4 : analytic_derivative_condition_65
  compatibility_condition_25 : local_section_analytic_derivative_condition_1
  analytic_integrability : analytic_derivative_condition_38
  analytic_differential_data_5 : complex_differentiability_condition
  structural_condition_2 : local_section_analytic_differential_condition
  auxiliary_hypothesis_16 : generic_point_bombieri_lang_height_bound
  extend : bombieri_lang_height_hypothesis
  local_trivialization_of_constant_fibers : BoxMeasureSpace
  ideal_field_condition : bombieri_lang_conjecture_9
  resolution : height_growth_condition
  principal : ideal_character_condition
  scheme_field_condition : bombieri_lang_condition_5
  algebra_condition_5 : bombieri_lang_conjecture_1
  dominating_transcendence_basis_holds : dominating_transcendence_basis
  continuous_polynomial_condition_33 : binary_growth_bound_condition
  polynomial_condition_8 : bombieri_lang_condition_6
  auxiliary_condition_2 : bombieri_lang_condition_7
  auxiliary_condition_26 : weighted_frame_bombieri_lang_conjecture
  initial_condition_6 : bombieri_lang_conjecture_5
  base_condition_25 : differential_measure_condition_8
  bombieri_lang_height_condition_holds_1 : polynomial_relation_bombieri_lang_condition
  component : bombieri_lang_condition

structure ModelLiftingPrinciples : Prop where
  analytic_continuity_law_1 : dual_tangent_criterion_of_prime_estimates
  dual_analytic_derivative_bound : analytic_derivative_bound_condition
  structural_condition_14 : polynomial_elimination_auxiliary_condition
  core_condition_17 : analytic_extension_of_differential_exactness
  polynomial_compatibility_1 : disc_family_control_of_analytic_extension
  sum_place_terms_sub_one_le : global_estimate_condition
  structural_compatibility_1 : finite_reduction_condition
  regular : polynomial_relation_principle
  rescale : analytic_family_exp_rescaling
  theta_table_of_lists : substitution_of_integral_polynomial_tests
  integral_estimate_4 : differential_condition_of_theta_table
  flow : homogeneous_system_condition_1
  families : structural_hypothesis
  continuous_measure_data : polynomial_elimination_base_hypothesis
  compatibility_condition_3 : lifting_principle
  integer_polynomial_height_1 : auxiliary_condition_20
  continuous_polynomial_data : polynomial_elimination_auxiliary_hypothesis
  structural_condition_11 : approximation_condition_2
  extension_condition_4 : comparison_principle_2
  initial_condition_9 : bombieri_lang_height_of_differential_data
  prime_level_bound_of_quaternary_bound : projective_chain_condition
  meromorphic_analytic_data : basic_condition
  comparison_condition_2 : uniform_height_of_differential_bounds
  scheme_spec : bombieri_lang_height_of_conjecture
  scheme_criterion_1 : resolution_condition_2
  finite_submodule_condition_18 : height_comparison_condition
  polynomial_identity_1 : homogeneous_expansion_after_coordinate_mul
  polynomial_bound_4 : basic_compatibility_condition
  intermediate_field_polynomial_condition_27 : uniform_bombieri_lang_of_dominating_basis
  coherence_condition : descent_condition_2
  closure_condition : independence_condition_1
  exists_supported_symplectic_reduction : number_field_height_bound_condition
  polynomial_result_eq_1 : abstract_relation_condition
  bombieri_lang_height_bound_holds : nonvanishing_condition
  height_filtration_condition_holds : auxiliary_comparison_condition_1

theorem dyadic_derivation_of_model_lifting (i : SmoothCenterResolutionWithNormalizedGap) (s : ModelLiftingPrinciples) : bombieri_lang_height_bound_1 ∧ height_filtration_condition := by
  have analytic_continuity_law_1 : analytic_derivative_condition_3 := s.analytic_continuity_law_1 i.regularity_condition_1 i.analytic_polynomial_condition_23
  have dual_analytic_derivative_bound : local_section_derivative_bound := s.dual_analytic_derivative_bound i.analytic_matrix_condition_11 i.regularity_condition_1 i.analytic_polynomial_condition_23 analytic_continuity_law_1
  have structural_condition_14 : DifferentialExactnessHypotheses := s.structural_condition_14 i.analytic_matrix_condition_11 i.real_log_condition i.regularity_condition_1 i.analytic_polynomial_condition_23
  have core_condition_17 : curve_bound_dilation_estimate := s.core_condition_17 i.regularity_condition_1 structural_condition_14
  have polynomial_compatibility_1 : analytic_differentiability_condition_11 := s.polynomial_compatibility_1 i.finite_type_condition_9 i.idempotent
  have sum_place_terms_sub_one_le : analytic_regularity_condition_8 := s.sum_place_terms_sub_one_le i.analytic_polynomial_condition_23 analytic_continuity_law_1
  have structural_compatibility_1 : bounded_analytic_curve_approximation := s.structural_compatibility_1 i.analytic_measure_law i.regularity_condition_1 i.analytic_polynomial_condition_23 i.differential_integrability analytic_continuity_law_1
    structural_condition_14 core_condition_17 polynomial_compatibility_1 sum_place_terms_sub_one_le
  have regular : Regular_1 := s.regular i.regularity_condition_1 i.differential_integrability core_condition_17
  have rescale : analytic_family_exp_rescaling := s.rescale
  have theta_table_of_lists : The_100 := s.theta_table_of_lists i.regularity_condition_1 i.analytic_polynomial_condition_23 analytic_continuity_law_1 structural_condition_14
  have integral_estimate_4 : cone_family_integral_bound := s.integral_estimate_4 i.analytic_matrix_condition_11 i.real_log_condition i.regularity_condition_1 i.analytic_polynomial_condition_23 i.continuous_differential_data i.regularity_condition_4
    analytic_continuity_law_1 structural_condition_14 theta_table_of_lists
  have flow : RegularDerivation := s.flow i.analytic_polynomial_condition_23
  have families : local_section_analytic_derivative_condition := s.families flow
  have continuous_measure_data : circle_average_variation_bound := s.continuous_measure_data i.real_log_condition i.regularity_condition_1 i.analytic_polynomial_condition_23
    structural_condition_14
  have compatibility_condition_3 : analytic_parametrization_condition := s.compatibility_condition_3 i.analytic_matrix_condition_11 i.real_log_condition i.regularity_condition_1 i.analytic_polynomial_condition_23
    i.compatibility_condition_25 i.analytic_integrability i.analytic_differential_data_5 analytic_continuity_law_1 structural_condition_14 rescale integral_estimate_4 families continuous_measure_data
  have integer_polynomial_height_1 : analytic_pointwise_lower_bound := s.integer_polynomial_height_1 i.regularity_condition_1 i.structural_condition_2 core_condition_17 polynomial_compatibility_1 structural_compatibility_1 regular
    compatibility_condition_3
  have continuous_polynomial_data : bombieri_lang_height_condition_3 := s.continuous_polynomial_data i.regularity_condition_1 i.analytic_polynomial_condition_23 analytic_continuity_law_1 structural_condition_14
  have structural_condition_11 : exists_common_minorant_with_error := s.structural_condition_11 i.analytic_matrix_condition_11 i.regularity_condition_1 i.analytic_polynomial_condition_23 i.auxiliary_hypothesis_16 structural_condition_14 continuous_polynomial_data
  have extension_condition_4 : bombieri_lang_height_condition_10 := s.extension_condition_4 i.analytic_matrix_condition_11 i.regularity_condition_1 i.analytic_polynomial_condition_23 structural_condition_14 continuous_polynomial_data structural_condition_11
  have initial_condition_9 : local_analytic_weight_condition := s.initial_condition_9 i.analytic_matrix_condition_11 i.regularity_condition_1 i.analytic_polynomial_condition_23 i.extend structural_condition_14
    continuous_polynomial_data extension_condition_4
  have prime_level_bound_of_quaternary_bound : local_height_control := s.prime_level_bound_of_quaternary_bound i.regularity_condition_1 i.analytic_polynomial_condition_23
  have meromorphic_analytic_data : integer_parameter_of_product_ne_zero := s.meromorphic_analytic_data i.analytic_matrix_condition_11 i.real_log_condition i.regularity_condition_1 analytic_continuity_law_1
  have comparison_condition_2 : exists_regular_weight_log_bound := s.comparison_condition_2 i.analytic_measure_law i.regularity_condition_1 i.local_trivialization_of_constant_fibers analytic_continuity_law_1
    dual_analytic_derivative_bound continuous_polynomial_data integer_polynomial_height_1 initial_condition_9
  have scheme_spec : bombieri_lang_height_statement := s.scheme_spec i.ideal_field_condition
  have scheme_criterion_1 : valuation_subalgebra_condition := s.scheme_criterion_1 i.resolution i.principal i.scheme_field_condition scheme_spec
  have finite_submodule_condition_18 : height_comparison_condition := s.finite_submodule_condition_18
  have polynomial_identity_1 : homogeneous_expansion_after_coordinate_mul := s.polynomial_identity_1
  have polynomial_bound_4 : bombieri_lang_differential_statement := s.polynomial_bound_4 i.analytic_polynomial_condition_23 i.algebra_condition_5 finite_submodule_condition_18 polynomial_identity_1
  have intermediate_field_polynomial_condition_27 : bombieri_lang_uniform_statement := s.intermediate_field_polynomial_condition_27 i.dominating_transcendence_basis_holds
  have coherence_condition : exists_cone_specialization_preserving_nonzero := s.coherence_condition i.regularity_condition_1 i.analytic_polynomial_condition_23 i.local_trivialization_of_constant_fibers i.continuous_polynomial_condition_33
    i.polynomial_condition_8 i.auxiliary_condition_2
  have closure_condition : exceptional_height_condition := s.closure_condition i.auxiliary_condition_2 meromorphic_analytic_data
  have exists_supported_symplectic_reduction : polynomial_relation_condition_1 := s.exists_supported_symplectic_reduction i.auxiliary_condition_26
  have polynomial_result_eq_1 : weighted_frame_polynomial_existence := s.polynomial_result_eq_1 i.initial_condition_6 i.base_condition_25 comparison_condition_2
    coherence_condition closure_condition exists_supported_symplectic_reduction
  have bombieri_lang_height_bound_holds : bombieri_lang_height_bound_1 := s.bombieri_lang_height_bound_holds prime_level_bound_of_quaternary_bound scheme_criterion_1 polynomial_bound_4 intermediate_field_polynomial_condition_27
    polynomial_result_eq_1
  have height_filtration_condition_holds : height_filtration_condition := s.height_filtration_condition_holds i.bombieri_lang_height_condition_holds_1 i.component bombieri_lang_height_bound_holds
  exact ⟨bombieri_lang_height_bound_holds, height_filtration_condition_holds⟩

end w_arith.Hyperbolic_1.Log_1
