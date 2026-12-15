import P.EtaleCoordinateChart_M89778

namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1

structure ArithmeticProductHypotheses : Prop where
  closure : Field.field_extension_type
  slope : Field.IntegralFieldExtensions_1.ApproximateInvariantBounds
  regular : Field.Regular_1
  exists_theta_mem_mul_with_smul_identity : Field.matrix_row_condition

def intermediate_field_derivation_condition_3 : Prop := ArithmeticProductHypotheses → torus_action_condition
def parameter_control_of_graded_coefficients : Prop := dedekind_global_condition_1 → ParameterFamilyControl
def field_relation_condition_1 : Prop := ArithmeticProductHypotheses → torus_action_condition → dedekind_global_condition_1 → dedekind_local_condition_1
def marked_subalgebra_of_local_global_conditions : Prop := dedekind_local_condition_1 → dedekind_global_condition_1 → MarkedSubalgebraFamily
def field_generator_condition : Prop := dedekind_global_condition_1 → ParameterFamilyControl → MarkedSubalgebraFamily → independent_embedding_ranges
def reduction_at_place_of_model_hypotheses : Prop := ArithmeticProductHypotheses → torus_action_condition → dedekind_local_condition_1 → MarkedSubalgebraFamily → is_compatible_complex_structure
def modular_independence_condition_2 : Prop := ArithmeticProductHypotheses → torus_action_condition → dedekind_local_condition_1 → GradedCoefficientSystem
def valuation_extension_polynomial_height_condition : Prop := ArithmeticProductHypotheses → torus_action_condition → dedekind_local_condition_1 → dedekind_global_condition_1 → ParameterFamilyControl → MarkedSubalgebraFamily → valuation_extension_bound
def field_extension_condition_3 : Prop := torus_action_condition → MarkedSubalgebraFamily → integral_extension_condition
def field_generation_property : Prop := ArithmeticProductHypotheses → torus_action_condition → dedekind_local_condition_1 → dedekind_global_condition_1 → valuation_extension_bound → integral_extension_condition → dedekind_extension_property
def dedekind_field_of_graded_coefficients : Prop := torus_action_condition → dedekind_local_condition_1 → independent_embedding_ranges → is_compatible_complex_structure → GradedCoefficientSystem → dedekind_extension_property → dedekind_field_condition_7
def field_factorization_condition : Prop := torus_action_condition → dedekind_global_condition_1 → MarkedSubalgebraFamily → dedekind_height_condition_5
def geometric_reduction_of_core_hypotheses : Prop := torus_action_condition → GeometricReductionHypotheses
def field_degree_condition_12 : Prop := torus_action_condition → GeometricReductionHypotheses → function_field_base_change_degree
def field_parameter_condition_3 : Prop := ArithmeticProductHypotheses → dedekind_local_condition_1 → dedekind_field_condition_7 → dedekind_height_condition_5 → function_field_base_change_degree → dedekind_base_change_condition
def field_basis_condition : Prop := dedekind_local_condition_1 → dedekind_global_condition_1 → ParameterFamilyControl → MarkedSubalgebraFamily → is_compatible_complex_structure → place_element_condition
def counting_profile_of_arithmetic_product : Prop := MarkedSubalgebraFamily → counting_profile_condition
def field_extension_property_2 : Prop := ArithmeticProductHypotheses → torus_action_condition → dedekind_local_condition_1 → MarkedSubalgebraFamily → place_element_condition → counting_profile_condition → exists_transcendental_with_degree_bound
def arithmetic_reduction_of_torus_action : Prop := ArithmeticProductHypotheses → torus_action_condition → dedekind_local_condition_1 → power_and_bounded_value_degree_bounds
def field_descent_hypothesis : Prop := ArithmeticProductHypotheses → dedekind_field_condition_7 → function_field_base_change_degree → dedekind_base_change_condition → DegreeLe_1 → boundedness_dedekind_hypothesis →
  adjoin_degree_preservation
def residue_ring_linear_independence_condition : Prop := faithfully_flat_complete_dvr_extension → Bounded_1 → ideal_growth_bound
def field_span_condition : Prop := dedekind_ideal_condition_5 → dedekind_specialization_condition_1 → affine_dedekind_model_membership
def field_map_condition : Prop := dedekind_ideal_condition_5 → dedekind_specialization_condition_1 → boundedness_dedekind_hypothesis → ideal_norm_condition_7
def submodule_condition : Prop := dedekind_ideal_condition_5 → dedekind_specialization_condition_1 → boundedness_dedekind_hypothesis → DifferentialCoordinateSystem
def field_extension_hypothesis : Prop := DifferentialCoordinateSystem → dedekind_specialization_condition_1 → boundedness_dedekind_hypothesis → affine_dedekind_model_and_unit_lift
def field_extension_condition_21 : Prop := dedekind_global_condition_1 → dedekind_ideal_condition_5 → boundedness_dedekind_hypothesis → affine_dedekind_model_membership → DifferentialCoordinateSystem → affine_dedekind_model_and_unit_lift → exists_compatible_valued_derivations
def dedekind_height_of_bounded_interpolation : Prop := DifferentialCoordinateSystem → dedekind_height_condition_12
def field_integrality_condition : Prop := dedekind_local_condition_1 → MarkedSubalgebraFamily → boundedness_dedekind_hypothesis → DifferentialCoordinateSystem → plane_point_data
def field_isomorphism_condition : Prop := dedekind_local_condition_1 → MarkedSubalgebraFamily → dedekind_global_condition_1 → ParameterFamilyControl → affine_dedekind_model_membership → ValuedEmbeddingAgreement
def binary_rational_region_reduction : Prop := dedekind_local_condition_1 → dedekind_global_condition_1 → boundedness_dedekind_hypothesis → dedekind_height_condition_12 → plane_point_data → ValuedEmbeddingAgreement → arithmetic_chart_valuation_condition
def field_scalar_condition : Prop := torus_action_condition → dedekind_local_condition_1 → ideal_growth_bound → Generate_1 → ValuedEmbeddingAgreement → arithmetic_chart_valuation_condition → simultaneous_flag_approximation
def subspace_degree_of_pairing_cone : Prop := torus_action_condition → dedekind_local_condition_1 → MarkedSubalgebraFamily → DifferentialCoordinateSystem → boundedness_dedekind_hypothesis → simultaneous_flag_approximation → SubspaceDegree
def integral_ideal_condition_of_interpolation : Prop := GeometricReductionHypotheses → dedekind_ideal_condition_5 → faithfully_flat_complete_dvr_extension → Bounded_1 → DifferentialCoordinateSystem → submodule_fg_of_finite_dimensional_containment
def dedekind_domain_of_regular_extension : Prop := DifferentialCoordinateSystem → boundedness_dedekind_hypothesis → submodule_fg_of_finite_dimensional_containment → exists_image_submodule_same_finrank
def field_specialization_condition_4 : Prop := MarkedSubalgebraFamily → DifferentialCoordinateSystem → boundedness_dedekind_hypothesis → exists_compatible_valued_derivations → plane_point_data → SubspaceDegree → dedekind_ideal_condition
def field_element_condition : Prop := ArithmeticProductHypotheses → torus_action_condition → counting_profile_condition → power_and_bounded_value_degree_bounds → DifferentialCoordinateSystem → plane_point_data → SubspaceDegree → exists_image_submodule_same_finrank →
  dedekind_prime_condition_1
def field_relation_condition_3 : Prop := torus_action_condition → dedekind_height_condition_12 → SubspaceDegree → dedekind_ideal_condition → dedekind_prime_condition_1 → differential_matrix_model_space_eq
def field_descent_condition_5 : Prop := GeometricReductionHypotheses → function_field_base_change_degree → torus_place_compatibility → dedekind_factorization_condition_2 → has_prime_decomposition_1
def field_product_condition : Prop := boundedness_dedekind_hypothesis → torus_place_compatibility → has_prime_decomposition_1 → differential_matrix_model_space_eq → dedekind_norm_condition
def field_extension_criterion : Prop := boundedness_dedekind_hypothesis → DifferentialCoordinateSystem → dedekind_norm_condition → differential_model_is_function_field
def ideal_bound_predicate : Prop := dedekind_global_condition_1 → PolynomialFiberCharts → boundedness_dedekind_hypothesis → affine_dedekind_model_membership → DifferentialCoordinateSystem → ideal_bound_condition_2
def field_sum_condition : Prop := exists_compatible_valued_derivations → ideal_bound_condition_2 → differential_bounds_under_reduction
def valued_subfield_axiom : Prop := torus_action_condition → dedekind_field_condition_7 → affine_dedekind_model_membership → exists_image_submodule_same_finrank → ideal_bound_condition_2 → differential_bounds_under_reduction → number_ring_ideal_condition_1
def field_compatibility_1 : Prop := torus_action_condition → dedekind_field_condition_7 → exists_transcendental_with_degree_bound → power_and_bounded_value_degree_bounds → DegreeLe_1 → exists_image_submodule_same_finrank → dedekind_ideal_condition →
  dedekind_prime_condition_1 → differential_model_is_function_field → number_ring_ideal_condition_1 → weighted_witt_matrix_condition
def field_structure_condition_2 : Prop := dedekind_field_condition_7 → ideal_norm_condition_7 → DifferentialCoordinateSystem → weighted_witt_matrix_condition → valuation_subring_mem_iff_finite_place_le_one → LocalPolynomialReduction
def field_comparison_condition : Prop := ArithmeticProductHypotheses → dedekind_local_condition_1 → dedekind_field_condition_7 → dedekind_height_condition_5 → dedekind_number_field_condition_11
def arithmetic_valuation_condition_1 : Prop := valuation_tuple_compatibility → affine_chart_data → EtaleCoordinateChart → number_field_valuation_hypothesis_5
def field_extension_hypothesis_3 : Prop := exists_integral_model_1 → geometric_valuation_condition
def field_inverse_condition : Prop := dedekind_global_condition_1 → dedekind_specialization_condition_1 → dedekind_ideal_condition_5 → valuation_tuple_compatibility → affine_chart_data → EtaleCoordinateChart → valuative_scheme_condition
def intermediate_field_integrality_condition_1 : Prop := valuative_scheme_condition → is_adapted_family
def field_extension_hypothesis_1 : Prop := dedekind_global_condition_1 → MarkedSubalgebraFamily → affine_chart_data → valuative_scheme_condition → compatible_chart_subalgebras
def intermediate_field_condition_12 : Prop := valuative_scheme_condition → bombieri_lang_height_hypothesis
def birational_of_bounded_height_interpolation : Prop := bombieri_lang_height_hypothesis → Birational_1
def pole_bound_data_of_witt_specialization : Prop := polynomial_aux_type → PoleBoundData
def field_extension_condition_33 : Prop := polynomial_aux_type → valuative_scheme_condition_1 → reciprocal_chart_properness_and_smoothness
def field_descent_condition_1 : Prop := polynomial_aux_type → has_valuation_center
def field_base_change_condition : Prop := GeometricReductionHypotheses → geometrically_integral_of_transcendental
def field_extension_condition_2 : Prop := ArithmeticProductHypotheses → torus_action_condition → dedekind_local_condition_1 → dedekind_height_condition_5 → reciprocal_chart_properness_and_smoothness → geometrically_integral_of_transcendental → exists_smooth_curve_with_compatible_charts
def field_embedding_condition_7 : Prop := Birational_1 → LaurentExponentData
def field_power_condition : Prop := dedekind_field_condition_7 → valuative_scheme_condition → valuation_center_condition → is_adapted_family → CMFieldProperties_1
def field_descent_property : Prop := MarkedSubalgebraFamily → valuation_rings_and_laurent_series_embeddings → affine_chart_data → valuative_scheme_condition → is_adapted_family → punctured_curve_sections
def field_polynomial_condition_5 : Prop := PoleBoundData → exists_smooth_curve_with_compatible_charts → bounded_integer_labels_data_nonempty
def field_embedding_property : Prop := dedekind_field_condition_7 → compatible_chart_subalgebras → Birational_1 → PoleBoundData → exists_smooth_curve_with_compatible_charts → CMFieldProperties_1 → uniform_mordell_count_bound_1
def field_coordinate_condition_1 : Prop := LocalPolynomialReduction → dedekind_number_field_condition_11 → number_field_valuation_hypothesis_5 → exists_integral_model_1 → geometric_valuation_condition → Birational_1 → PoleBoundData →
  reciprocal_chart_properness_and_smoothness → has_valuation_center → exists_smooth_curve_with_compatible_charts → CMFieldProperties_1 → TateNormalFormCoordinates
def field_coordinate_condition_4 : Prop := dedekind_field_condition_7 → matrix_family_continuity_condition → CMFieldProperties_1 → punctured_curve_sections → bounded_integer_labels_data_nonempty → TateNormalFormCoordinates → valuation_subring_mem_iff_finite_place_le_one →
  reduction_at_place

structure ModelLiftingPrinciples : Prop where
  adjoin_data_eq : intermediate_field_derivation_condition_3
  dedekind_domain_eq : dedekind_global_condition_1
  measure_differential_eq : parameter_control_of_graded_coefficients
  intermediate_valuation_eq : field_relation_condition_1
  integral_valuation_eq : marked_subalgebra_of_local_global_conditions
  submodule_valuation_eq : field_generator_condition
  valuation_extension_eq : reduction_at_place_of_model_hypotheses
  matrix_valuation_eq : modular_independence_condition_2
  dedekind_place_bound_1 : valuation_extension_polynomial_height_condition
  valuation_inverse_mem : field_extension_condition_3
  dedekind_field_criterion_2 : field_generation_property
  eventual_submodule_rank : dedekind_field_of_graded_coefficients
  dedekind_smoothness : field_factorization_condition
  integral_differential_matrix : geometric_reduction_of_core_hypotheses
  finite_adjoin_extension : field_degree_condition_12
  scalar_extension_dimension : field_parameter_condition_3
  adjoin_ideal_mem : adjoin_base_change_eq_top
  dedekind_sub_mem : field_basis_condition
  polynomial_measure_bound_6 : counting_profile_of_arithmetic_product
  valuation_degree_bound : field_extension_property_2
  intermediate_span_bound : arithmetic_reduction_of_torus_action
  valuation_polynomial_criterion_2 : valuation_rings_and_laurent_series_embeddings
  valuation_trace_bound : DegreeLe_1
  absolute_value_transport : matrix_family_continuity_condition
  valuation_ideal_witness : boundedness_dedekind_hypothesis
  field_element_factorization_1 : field_descent_hypothesis
  integral_polynomial_lift_1 : dedekind_ideal_condition_5
  dedekind_intermediate_bound : dedekind_specialization_condition_1
  polynomial_differential_map : PolynomialFiberCharts
  valuation_faithfully_flat : faithfully_flat_complete_dvr_extension
  valuation_span_mem : Bounded_1
  integral_tensor_difference : residue_ring_linear_independence_condition
  valuation_ideal_proper : Generate_1
  polynomial_ring_presentation : field_span_condition
  valuation_polynomial_kernel : field_map_condition
  valuation_extension_bound_11 : submodule_condition
  uniformizer_mul : field_extension_hypothesis
  valuation_prime_mem : field_extension_condition_21
  valuation_ideal_eq_1 : dedekind_height_of_bounded_interpolation
  algebra_power_obstruction : field_integrality_condition
  dedekind_finite_approximation : field_isomorphism_condition
  integral_valuation_compatibility : binary_rational_region_reduction
  integral_log_derivative : field_scalar_condition
  sum_local_degrees_1 : subspace_degree_of_pairing_cone
  valuation_independence_criterion_2 : integral_ideal_condition_of_interpolation
  independent_span_rank : dedekind_domain_of_regular_extension
  finite_valuation_support_3 : field_specialization_condition_4
  intermediate_submodule_bound : field_element_condition
  adjoin_finrank_bound : field_relation_condition_3
  integral_quotient_equiv : torus_place_compatibility
  valuation_localization_mul : dedekind_factorization_condition_2
  polynomial_field_embedding : field_descent_condition_5
  ideal_map_valuation : field_product_condition
  valuation_integrality_criterion : field_extension_criterion
  value_group_witness : ideal_bound_predicate
  valuation_submodule_image : field_sum_condition
  submodule_finrank_le : valued_subfield_axiom
  exists_parameter_of_valuation : field_compatibility_1
  finite_place_le_one : valuation_subring_mem_iff_finite_place_le_one
  dedekind_curve_atlas : field_structure_condition_2
  finite_field_extension : field_comparison_condition
  valuative_lift_unique : valuation_tuple_compatibility
  valuation_germ_lift : affine_chart_data
  exists_etale_chart : EtaleCoordinateChart
  valuation_comap_mem : arithmetic_valuation_condition_1
  valuative_geometry_criterion : exists_integral_model_1
  valuation_open_bound : field_extension_hypothesis_3
  dedekind_valuation_subring_eq : field_inverse_condition
  scheme_field_algebra : valuation_center_condition
  valuation_point_equiv : intermediate_field_integrality_condition_1
  dedekind_regular_function : field_extension_hypothesis_1
  generic_point_ext : intermediate_field_condition_12
  spec_iso : birational_of_bounded_height_interpolation
  integral_section_mem : polynomial_aux_type
  scheme_rational_function : pole_bound_data_of_witt_specialization
  pullback_diagonal_identity : valuative_scheme_condition_1
  smooth_spec : field_extension_condition_33
  valuative_morphism_bound : field_descent_condition_1
  integral_point_lift : field_base_change_condition
  affine_open_range : field_extension_condition_2
  field_classification : field_embedding_condition_7
  number_field_curve_invariant : field_power_condition
  valuation_adjoin_image : field_descent_property
  exists_invariant_subspace : field_polynomial_condition_5
  scheme_invariant_eq : field_embedding_property
  valuative_square_paste : field_coordinate_condition_1
  finite_place_maximal_ideal : field_coordinate_condition_4

structure GeometricAuxiliaryHypotheses : Prop where
  differential_membership_iff : CMFieldProperties_1
  punctured_curve_sections_hold : punctured_curve_sections
  tate_normal_form_coordinates : TateNormalFormCoordinates
  number_field_matrix_result : bounded_integer_labels_data_nonempty
  smooth_curve_field_condition : uniform_mordell_count_bound_1
  birational : Birational_1
  dedekind_data : reduction_at_place
  classes : LaurentExponentData
  dedekind_field_condition_verified : dedekind_field_condition_7
  algebra_condition : function_field_base_change_degree
  dedekind_domain_condition_12 : dedekind_base_change_condition
  embedded_intermediate_field : adjoin_base_change_eq_top
  intermediate_field_valuation_data : adjoin_degree_preservation
  transport : matrix_family_continuity_condition
  standard : dedekind_local_condition_1
  exists_composite_valuation_subring : boundedness_dedekind_hypothesis
  valuation_subring_of_subalgebra : valuation_subring_mem_iff_finite_place_le_one

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (e : ArithmeticProductHypotheses) : GeometricAuxiliaryHypotheses :=
  have finite_index_condition_42 := s.adjoin_data_eq e
  have dedekind_condition_7 := s.dedekind_domain_eq
  have eval_homogeneous_component_eq_zero_3 := s.measure_differential_eq dedekind_condition_7
  have valuation_submodule_condition_4 := s.intermediate_valuation_eq e finite_index_condition_42 dedekind_condition_7
  have marked_subalgebras := s.integral_valuation_eq valuation_submodule_condition_4 dedekind_condition_7
  have independent' := s.submodule_valuation_eq dedekind_condition_7 eval_homogeneous_component_eq_zero_3 marked_subalgebras
  have integer_matrix_condition := s.valuation_extension_eq e finite_index_condition_42 valuation_submodule_condition_4 marked_subalgebras
  have graded_coefficient_system := s.matrix_valuation_eq e finite_index_condition_42 valuation_submodule_condition_4
  have generator' := s.dedekind_place_bound_1 e finite_index_condition_42 valuation_submodule_condition_4 dedekind_condition_7 eval_homogeneous_component_eq_zero_3 marked_subalgebras
  have valuation_algebra_condition := s.valuation_inverse_mem finite_index_condition_42 marked_subalgebras
  have number_field_integral_data := s.dedekind_field_criterion_2 e finite_index_condition_42 valuation_submodule_condition_4 dedekind_condition_7 generator' valuation_algebra_condition
  have algebra_extension_condition := s.eventual_submodule_rank finite_index_condition_42 valuation_submodule_condition_4 independent' integer_matrix_condition graded_coefficient_system number_field_integral_data
  have ring_algebra_condition_4 := s.dedekind_smoothness finite_index_condition_42 dedekind_condition_7 marked_subalgebras
  have geometric_reduction := s.integral_differential_matrix finite_index_condition_42
  have algebra_condition_7 := s.finite_adjoin_extension finite_index_condition_42 geometric_reduction
  have dedekind_field_condition_73 := s.scalar_extension_dimension e valuation_submodule_condition_4 algebra_extension_condition ring_algebra_condition_4 algebra_condition_7
  have number_field_ideal_data := s.adjoin_ideal_mem
  have prime_matrix_condition_11 := s.dedekind_sub_mem valuation_submodule_condition_4 dedekind_condition_7 eval_homogeneous_component_eq_zero_3 marked_subalgebras integer_matrix_condition
  have natural_index_set := s.polynomial_measure_bound_6 marked_subalgebras
  have valuation_condition_11 := s.valuation_degree_bound e finite_index_condition_42 valuation_submodule_condition_4 marked_subalgebras prime_matrix_condition_11 natural_index_set
  have dedekind_condition_11 := s.intermediate_span_bound e finite_index_condition_42 valuation_submodule_condition_4
  have valuation_condition_6 := s.valuation_polynomial_criterion_2
  have degree_bound_10 := s.valuation_trace_bound
  have matrix_continuity_3 := s.absolute_value_transport
  have field_valuation_condition_13 := s.valuation_ideal_witness
  have valuation_data := s.field_element_factorization_1 e algebra_extension_condition algebra_condition_7 dedekind_field_condition_73 degree_bound_10 field_valuation_condition_13
  have integrality_condition_9 := s.integral_polynomial_lift_1
  have field_ideal_condition := s.dedekind_intermediate_bound
  have multivariate_polynomial_data_3 := s.polynomial_differential_map
  have ideal_valuation_condition_4 := s.valuation_faithfully_flat
  have bounded' := s.valuation_span_mem
  have number_field_differential_data := s.integral_tensor_difference ideal_valuation_condition_4 bounded'
  have generators_1 := s.valuation_ideal_proper
  have algebra_condition_4 := s.polynomial_ring_presentation integrality_condition_9 field_ideal_condition
  have adjoin_data := s.valuation_polynomial_kernel integrality_condition_9 field_ideal_condition field_valuation_condition_13
  have coordinates_1 := s.valuation_extension_bound_11 integrality_condition_9 field_ideal_condition field_valuation_condition_13
  have ideal_condition_4 := s.uniformizer_mul coordinates_1 field_ideal_condition field_valuation_condition_13
  have field_valuation_property := s.valuation_prime_mem dedekind_condition_7 integrality_condition_9 field_valuation_condition_13 algebra_condition_4 coordinates_1 ideal_condition_4
  have dedekind_condition_9 := s.valuation_ideal_eq_1 coordinates_1
  have polynomial_data_1 := s.algebra_power_obstruction valuation_submodule_condition_4 marked_subalgebras field_valuation_condition_13 coordinates_1
  have match' := s.dedekind_finite_approximation valuation_submodule_condition_4 marked_subalgebras dedekind_condition_7 eval_homogeneous_component_eq_zero_3 algebra_condition_4
  have finite_family_data := s.integral_valuation_compatibility valuation_submodule_condition_4 dedekind_condition_7 field_valuation_condition_13 dedekind_condition_9 polynomial_data_1 match'
  have dedekind_domain_condition_4 := s.integral_log_derivative finite_index_condition_42 valuation_submodule_condition_4 number_field_differential_data generators_1 match' finite_family_data
  have subspace_degree_1 := s.sum_local_degrees_1 finite_index_condition_42 valuation_submodule_condition_4 marked_subalgebras coordinates_1 field_valuation_condition_13 dedekind_domain_condition_4
  have finite_index_data_1 := s.valuation_independence_criterion_2 geometric_reduction integrality_condition_9 ideal_valuation_condition_4 bounded' coordinates_1
  have dimension' := s.independent_span_rank coordinates_1 field_valuation_condition_13 finite_index_data_1
  have dedekind_ideal_condition_34 := s.finite_valuation_support_3 marked_subalgebras coordinates_1 field_valuation_condition_13 field_valuation_property polynomial_data_1 subspace_degree_1
  have dedekind_extension_condition_43 := s.intermediate_submodule_bound e finite_index_condition_42 natural_index_set dedekind_condition_11 coordinates_1 polynomial_data_1 subspace_degree_1 dimension'
  have dedekind_condition_3 := s.adjoin_finrank_bound finite_index_condition_42 dedekind_condition_9 subspace_degree_1 dedekind_ideal_condition_34 dedekind_extension_condition_43
  have intermediate_valuation_3 := s.integral_quotient_equiv
  have field_ring_compatibility_4 := s.valuation_localization_mul
  have intermediate_polynomial_data_1 := s.polynomial_field_embedding geometric_reduction algebra_condition_7 intermediate_valuation_3 field_ring_compatibility_4
  have valued_field_condition_3 := s.ideal_map_valuation field_valuation_condition_13 intermediate_valuation_3 intermediate_polynomial_data_1 dedekind_condition_3
  have number_ring_condition_1 := s.valuation_integrality_criterion field_valuation_condition_13 coordinates_1 valued_field_condition_3
  have derive' := s.value_group_witness dedekind_condition_7 multivariate_polynomial_data_3 field_valuation_condition_13 algebra_condition_4 coordinates_1
  have dedekind_ideal_condition_56 := s.valuation_submodule_image field_valuation_property derive'
  have dedekind_extension_condition_24 := s.submodule_finrank_le finite_index_condition_42 algebra_extension_condition algebra_condition_4 dimension' derive' dedekind_ideal_condition_56
  have filtration_compatibility := s.exists_parameter_of_valuation finite_index_condition_42 algebra_extension_condition valuation_condition_11 dedekind_condition_11 degree_bound_10 dimension' dedekind_ideal_condition_34
    dedekind_extension_condition_43 number_ring_condition_1 dedekind_extension_condition_24
  have dedekind_condition_10 := s.finite_place_le_one
  have prime_condition := s.dedekind_curve_atlas algebra_extension_condition adjoin_data coordinates_1 filtration_compatibility dedekind_condition_10
  have height_one_prime_data_1 := s.finite_field_extension e valuation_submodule_condition_4 algebra_extension_condition ring_algebra_condition_4
  have specialization_of_aeval_relations := s.valuative_lift_unique
  have sections' := s.valuation_germ_lift
  have etale_chart := s.exists_etale_chart
  have number_field_condition_24 := s.valuation_comap_mem specialization_of_aeval_relations sections' etale_chart
  have valuation_geometry := s.valuative_geometry_criterion
  have geometric_valuation_condition_3 := s.valuation_open_bound valuation_geometry
  have dedekind_domain_data_1 := s.dedekind_valuation_subring_eq dedekind_condition_7 field_ideal_condition integrality_condition_9 specialization_of_aeval_relations sections' etale_chart
  have field_algebra_condition_3 := s.scheme_field_algebra
  have adapted_family_of_theta_relations := s.valuation_point_equiv dedekind_domain_data_1
  have submodule_condition_5 := s.dedekind_regular_function dedekind_condition_7 marked_subalgebras sections' dedekind_domain_data_1
  have exists_complex_embedding_extension := s.generic_point_ext dedekind_domain_data_1
  have birational_data := s.spec_iso exists_complex_embedding_extension
  have polynomial_data_14 := s.integral_section_mem
  have pole_bound_data := s.scheme_rational_function polynomial_data_14
  have field_ring_condition := s.pullback_diagonal_identity
  have valuation_geometry_data := s.smooth_spec polynomial_data_14 field_ring_condition
  have geometric_valuation_data_1 := s.valuative_morphism_bound polynomial_data_14
  have associated_scheme_1 := s.integral_point_lift geometric_reduction
  have scheme_data_3 := s.affine_open_range e finite_index_condition_42 valuation_submodule_condition_4 ring_algebra_condition_4 valuation_geometry_data associated_scheme_1
  have laurent_exponents := s.field_classification birational_data
  have words' := s.number_field_curve_invariant algebra_extension_condition dedekind_domain_data_1 field_algebra_condition_3 adapted_family_of_theta_relations
  have valuation_field_data := s.valuation_adjoin_image marked_subalgebras valuation_condition_6 sections' dedekind_domain_data_1 adapted_family_of_theta_relations
  have number_field_matrix := s.exists_invariant_subspace pole_bound_data scheme_data_3
  have field_condition_1 := s.scheme_invariant_eq algebra_extension_condition submodule_condition_5 birational_data pole_bound_data scheme_data_3 words'
  have number_field_valuation_condition_75 := s.valuative_square_paste prime_condition height_one_prime_data_1 number_field_condition_24 valuation_geometry geometric_valuation_condition_3 birational_data pole_bound_data
    valuation_geometry_data geometric_valuation_data_1 scheme_data_3 words'
  have dedekind_data_1 := s.finite_place_maximal_ideal algebra_extension_condition matrix_continuity_3 words' valuation_field_data number_field_matrix number_field_valuation_condition_75 dedekind_condition_10
  ⟨words', valuation_field_data, number_field_valuation_condition_75, number_field_matrix, field_condition_1, birational_data, dedekind_data_1, laurent_exponents, algebra_extension_condition,
    algebra_condition_7, dedekind_field_condition_73, number_field_ideal_data, valuation_data, matrix_continuity_3, valuation_submodule_condition_4, field_valuation_condition_13, dedekind_condition_10⟩

end w_arith.SmoothCurve_1
