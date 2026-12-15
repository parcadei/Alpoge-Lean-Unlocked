import P.SublatticeShiftAndTailConditions_M19145

namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1

structure UnipotentCellHypotheses : Prop extends ArithmeticProductHypotheses where
  cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses
  absolute_value_extension_laws : Field.AbsoluteValueExtensionLaws
  dedekind_condition_6 : Field.dedekind_extension_condition_5
  card_mul_error_le : Field.regular_away_from_pole_integral_closure
  field_polynomial_data : Field.exists_image_submodule_same_finrank
  expansion : Field.weighted_norm_specialization_condition
  integer_matrix_condition_3 : Field.IntegralFieldExtensions_1.is_compatible_complex_structure

structure SlopeComparisonHypotheses : Prop extends UnipotentCellHypotheses where
  finite_index_condition_42 : torus_action_condition
  dedekind_condition_7 : dedekind_global_condition_1
  eval_homogeneous_component_eq_zero_3 : ParameterFamilyControl
  valuation_submodule_condition_4 : dedekind_local_condition_1
  marked_subalgebras : MarkedSubalgebraFamily
  independent' : independent_embedding_ranges
  integer_matrix_condition : is_compatible_complex_structure
  graded_coefficient_system : GradedCoefficientSystem
  generator' : valuation_extension_bound
  valuation_algebra_condition : integral_extension_condition
  number_field_integral_data : dedekind_extension_property
  algebra_extension_condition : dedekind_field_condition_7
  ring_algebra_condition_4 : dedekind_height_condition_5
  geometric_reduction : GeometricReductionHypotheses
  algebra_condition_7 : function_field_base_change_degree
  dedekind_field_condition_73 : dedekind_base_change_condition
  number_field_ideal_data : adjoin_base_change_eq_top
  prime_matrix_condition_11 : place_element_condition
  natural_index_set : counting_profile_condition
  valuation_condition_11 : exists_transcendental_with_degree_bound
  dedekind_condition_11 : power_and_bounded_value_degree_bounds
  valuation_condition_6 : valuation_rings_and_laurent_series_embeddings
  degree_bound_10 : DegreeLe_1
  matrix_continuity_3 : matrix_family_continuity_condition
  field_valuation_condition_13 : boundedness_dedekind_hypothesis
  valuation_data : adjoin_degree_preservation
  integrality_condition_9 : dedekind_ideal_condition_5
  field_ideal_condition : dedekind_specialization_condition_1
  multivariate_polynomial_data_3 : PolynomialFiberCharts
  ideal_valuation_condition_4 : faithfully_flat_complete_dvr_extension
  bounded' : Bounded_1
  number_field_differential_data : ideal_growth_bound
  generators_1 : Generate_1
  algebra_condition_4 : affine_dedekind_model_membership
  adjoin_data : ideal_norm_condition_7
  coordinates_1 : DifferentialCoordinateSystem
  ideal_condition_4 : affine_dedekind_model_and_unit_lift
  field_valuation_property : exists_compatible_valued_derivations
  dedekind_condition_9 : dedekind_height_condition_12
  polynomial_data_1 : plane_point_data
  match' : ValuedEmbeddingAgreement
  finite_family_data : arithmetic_chart_valuation_condition
  dedekind_domain_condition_4 : simultaneous_flag_approximation
  subspace_degree_1 : SubspaceDegree
  finite_index_data_1 : submodule_fg_of_finite_dimensional_containment
  dimension' : exists_image_submodule_same_finrank
  dedekind_ideal_condition_34 : dedekind_ideal_condition
  dedekind_extension_condition_43 : dedekind_prime_condition_1
  dedekind_condition_3 : differential_matrix_model_space_eq
  intermediate_valuation_3 : torus_place_compatibility
  field_ring_compatibility_4 : dedekind_factorization_condition_2
  intermediate_polynomial_data_1 : has_prime_decomposition_1
  valued_field_condition_3 : dedekind_norm_condition
  number_ring_condition_1 : differential_model_is_function_field
  derive' : ideal_bound_condition_2
  dedekind_ideal_condition_56 : differential_bounds_under_reduction
  dedekind_extension_condition_24 : number_ring_ideal_condition_1
  filtration_compatibility : weighted_witt_matrix_condition
  dedekind_condition_10 : valuation_subring_mem_iff_finite_place_le_one
  prime_condition : LocalPolynomialReduction
  height_one_prime_data_1 : dedekind_number_field_condition_11
  specialization_of_aeval_relations : valuation_tuple_compatibility
  sections' : affine_chart_data
  etale_chart : EtaleCoordinateChart
  number_field_condition_24 : number_field_valuation_hypothesis_5
  valuation_geometry : exists_integral_model_1
  geometric_valuation_condition_3 : geometric_valuation_condition
  dedekind_domain_data_1 : valuative_scheme_condition
  field_algebra_condition_3 : valuation_center_condition
  adapted_family_of_theta_relations : is_adapted_family
  submodule_condition_5 : compatible_chart_subalgebras
  exists_complex_embedding_extension : bombieri_lang_height_hypothesis
  birational_data : Birational_1
  polynomial_data_14 : polynomial_aux_type
  pole_bound_data : PoleBoundData
  field_ring_condition : valuative_scheme_condition_1
  valuation_geometry_data : reciprocal_chart_properness_and_smoothness
  geometric_valuation_data_1 : has_valuation_center
  associated_scheme_1 : geometrically_integral_of_transcendental
  scheme_data_3 : exists_smooth_curve_with_compatible_charts
  laurent_exponents : LaurentExponentData
  words' : CMFieldProperties_1
  valuation_field_data : punctured_curve_sections
  number_field_matrix : bounded_integer_labels_data_nonempty
  field_condition_1 : uniform_mordell_count_bound_1
  number_field_valuation_condition_75 : TateNormalFormCoordinates
  dedekind_data_1 : reduction_at_place

theorem ModelLiftingPrinciples.before (s : ModelLiftingPrinciples) (f : UnipotentCellHypotheses) : SlopeComparisonHypotheses :=
  have e := f.toArithmeticProductHypotheses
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
  ⟨f, finite_index_condition_42, dedekind_condition_7, eval_homogeneous_component_eq_zero_3, valuation_submodule_condition_4, marked_subalgebras, independent', integer_matrix_condition, graded_coefficient_system, generator', valuation_algebra_condition,
    number_field_integral_data, algebra_extension_condition, ring_algebra_condition_4, geometric_reduction, algebra_condition_7, dedekind_field_condition_73, number_field_ideal_data, prime_matrix_condition_11, natural_index_set,
    valuation_condition_11, dedekind_condition_11, valuation_condition_6, degree_bound_10, matrix_continuity_3, field_valuation_condition_13, valuation_data, integrality_condition_9,
    field_ideal_condition, multivariate_polynomial_data_3, ideal_valuation_condition_4, bounded', number_field_differential_data, generators_1, algebra_condition_4, adjoin_data, coordinates_1,
    ideal_condition_4, field_valuation_property, dedekind_condition_9, polynomial_data_1, match', finite_family_data, dedekind_domain_condition_4, subspace_degree_1, finite_index_data_1, dimension',
    dedekind_ideal_condition_34, dedekind_extension_condition_43, dedekind_condition_3, intermediate_valuation_3, field_ring_compatibility_4, intermediate_polynomial_data_1, valued_field_condition_3,
    number_ring_condition_1, derive', dedekind_ideal_condition_56, dedekind_extension_condition_24, filtration_compatibility, dedekind_condition_10, prime_condition, height_one_prime_data_1, specialization_of_aeval_relations,
    sections', etale_chart, number_field_condition_24, valuation_geometry, geometric_valuation_condition_3, dedekind_domain_data_1, field_algebra_condition_3, adapted_family_of_theta_relations,
    submodule_condition_5, exists_complex_embedding_extension, birational_data, polynomial_data_14, pole_bound_data, field_ring_condition, valuation_geometry_data, geometric_valuation_data_1, associated_scheme_1,
    scheme_data_3, laurent_exponents, words', valuation_field_data, number_field_matrix, field_condition_1, number_field_valuation_condition_75, dedekind_data_1⟩

def field_extension_condition_4 : Prop := SlopeComparisonHypotheses → bounded_sum_absolute_value_extension_condition
def field_embedding_condition_2 : Prop := SlopeComparisonHypotheses → bounded_sum_absolute_value_extension_condition → rational_generator_simple_pole
def theta_embedding_of_polynomial_pair : Prop := SlopeComparisonHypotheses → bounded_sum_absolute_value_extension_condition → ThetaRelationEmbedding
def field_condition : Prop := SlopeComparisonHypotheses → smooth_algebra_and_finite_integral_closure
def field_extension_condition_17 : Prop := SlopeComparisonHypotheses → bounded_sum_finite_place_condition
def field_embedding_condition_5 : Prop := SlopeComparisonHypotheses → bounded_sum_absolute_value_extension_condition → number_field_absolute_height_condition
def field_tower_condition_14 : Prop := SlopeComparisonHypotheses → exists_dominated_compatible_valued_derivations
def field_generation_condition_5 : Prop := SlopeComparisonHypotheses → local_absolute_value_condition_8
def field_generation_condition : Prop := SlopeComparisonHypotheses → exists_dominated_compatible_valued_derivations → local_absolute_value_condition_8 → global_absolute_value_condition_4
def field_basis_condition_2 : Prop := SlopeComparisonHypotheses → exists_dominated_compatible_valued_derivations → local_absolute_value_condition_8 → global_absolute_value_condition_4 → simultaneous_valuation_approximation_1
def field_extension_condition_32 : Prop := SlopeComparisonHypotheses → global_height_estimate
def field_generator_condition_4 : Prop := SlopeComparisonHypotheses → exists_dominated_compatible_valued_derivations → global_absolute_value_condition_4 → simultaneous_valuation_approximation_1 → global_height_estimate → finite_place_extension_condition
def field_structure_hypothesis : Prop := SlopeComparisonHypotheses → bounded_sum_absolute_value_extension_condition → ThetaRelationEmbedding → bounded_sum_finite_place_condition → number_field_absolute_height_condition → finite_place_extension_condition → finite_place_reduction_condition
def field_algebraic_condition : Prop := SlopeComparisonHypotheses → ThetaRelationEmbedding → smooth_algebra_and_finite_integral_closure → number_field_absolute_height_condition → finite_place_integrality_condition
def field_comparison_condition_1 : Prop := SlopeComparisonHypotheses → bounded_sum_absolute_value_extension_condition → finite_place_coordinate_condition
def field_transcendence_condition : Prop := SlopeComparisonHypotheses → number_field_absolute_height_condition → finite_place_coordinate_condition → finite_place_series_condition
def field_separability_condition : Prop := SlopeComparisonHypotheses → adjoin_root_unramified_iff_discr_unit
def field_extension_property_1 : Prop := SlopeComparisonHypotheses → rational_generator_simple_pole → ThetaRelationEmbedding → number_field_absolute_height_condition → finite_place_coefficient_condition
def field_extension_condition_34 : Prop := SlopeComparisonHypotheses → rational_generator_simple_pole → adjoin_root_unramified_iff_discr_unit → finite_place_coefficient_condition → finite_place_expansion_condition
def field_extension_hypothesis_2 : Prop := SlopeComparisonHypotheses → valuation_operator_compatibility
def number_field_absolute_value_law : Prop := SlopeComparisonHypotheses → witt_growth_condition
def field_normality_condition : Prop := SlopeComparisonHypotheses → bounded_sum_finite_place_bound_condition
def field_structure_condition : Prop := SlopeComparisonHypotheses → finite_place_compatibility_condition
def finite_place_uniformity_of_slope_comparison : Prop := SlopeComparisonHypotheses → finite_place_uniformity_condition
def field_coordinate_condition_2 : Prop := SlopeComparisonHypotheses → finite_place_pair_condition
def field_closure_condition : Prop := SlopeComparisonHypotheses → finite_place_embedding_condition
def field_generation_condition_1 : Prop := SlopeComparisonHypotheses → finite_place_reduction_condition → witt_growth_condition → bounded_sum_finite_place_bound_condition → finite_place_compatibility_condition → finite_place_specialization_condition
def field_extension_condition_26 : Prop := SlopeComparisonHypotheses → bounded_sum_absolute_value_extension_condition → smooth_algebra_and_finite_integral_closure → number_field_absolute_height_condition → witt_growth_condition → finite_place_uniformity_condition → finite_place_pair_condition →
  finite_place_embedding_condition → prime_field_compatibility_of_laurent_place
def field_generation_condition_2 : Prop := SlopeComparisonHypotheses → bounded_sum_absolute_value_extension_condition → witt_growth_condition → laurent_genus_and_radical_ideal_existence
def field_independence_condition : Prop := SlopeComparisonHypotheses → bounded_sum_absolute_value_extension_condition → witt_growth_condition → sharp_mordell_bound_8
def field_parameter_condition_1 : Prop := SlopeComparisonHypotheses → bounded_sum_absolute_value_extension_condition → witt_growth_condition → WeightedLevelRepresentation
def field_extension_condition_37 : Prop := SlopeComparisonHypotheses → rational_generator_simple_pole → witt_growth_condition → laurent_genus_and_radical_ideal_existence → sharp_mordell_bound_8 → genus_zero_and_separable_polynomial_realization
def field_specialization_condition : Prop := SlopeComparisonHypotheses → finite_place_integrality_condition → finite_place_series_condition → rational_generator_simple_pole → finite_place_expansion_condition → witt_growth_condition → finite_place_specialization_condition →
  prime_field_compatibility_of_laurent_place → sharp_mordell_hypothesis
def field_isomorphism_condition_2 : Prop := SlopeComparisonHypotheses → ThetaRelationEmbedding → prime_field_compatibility_of_laurent_place → sharp_mordell_hypothesis → auxiliary_lie_span_condition

structure IntegralMatrixFieldLaws : Prop where
  extension_valuation_eq : field_extension_condition_4
  intermediate_valuation_eq_1 : field_embedding_condition_2
  field_result_eq : theta_embedding_of_polynomial_pair
  number_field_valuation_eq_1 : field_condition
  integral_ideal_eq_1 : field_extension_condition_17
  field_identity_eq_1 : field_embedding_condition_5
  polynomial_valuation_eq : field_tower_condition_14
  ideal_valuation_eq : field_generation_condition_5
  valuation_ideal_compatibility : field_generation_condition
  dedekind_domain_eq_1 : field_basis_condition_2
  integral_valuation_eq_1 : field_extension_condition_32
  valuation_integrality_eq : field_generator_condition_4
  field_compatibility_2 : field_structure_hypothesis
  valuation_ideal_eq : field_algebraic_condition
  absolute_value_eq : field_comparison_condition_1
  ideal_ring_eq : field_transcendence_condition
  polynomial_ideal_eq : field_separability_condition
  number_field_absolute_value_eq_1 : field_extension_property_1
  absolute_value_compatibility_23 : field_extension_condition_34
  number_field_valuation_compatibility : field_extension_hypothesis_2
  geometric_valuation_eq : number_field_absolute_value_law
  scheme_geometry_eq : field_normality_condition
  geometric_valuation_eq_1 : field_structure_condition
  valuation_geometry_eq : finite_place_uniformity_of_slope_comparison
  geometric_valuation_compatibility : field_coordinate_condition_2
  scheme_geometry_compatibility : field_closure_condition
  height_one_prime_eq : field_generation_condition_1
  dedekind_structure_eq : field_extension_condition_26
  ideal_valuation_compatibility : field_generation_condition_2
  dedekind_domain_compatibility : field_independence_condition
  valuation_ideal_identity : field_parameter_condition_1
  intermediate_field_polynomial_eq : field_extension_condition_37
  polynomial_field_eq : field_specialization_condition
  ideal_valuation_identity : field_isomorphism_condition_2

structure WeightedLevelHypotheses : Prop where
  field_property : laurent_genus_and_radical_ideal_existence
  ideal_field_property : sharp_mordell_bound_8
  values : WeightedLevelRepresentation
  field_compatibility : genus_zero_and_separable_polynomial_realization
  sharp_mordell_hypothesis_holds : sharp_mordell_hypothesis
  residue_field_specialization : auxiliary_lie_span_condition
  curve_chart_of_generic_point : valuation_operator_compatibility

theorem IntegralMatrixFieldLaws.top (s : IntegralMatrixFieldLaws) (b : SlopeComparisonHypotheses) : WeightedLevelHypotheses :=
  have h_loc_15494 := s.extension_valuation_eq b
  have h_loc_8627 := s.intermediate_valuation_eq_1 b h_loc_15494
  have h_loc_12076 := s.field_result_eq b h_loc_15494
  have h_loc_5572 := s.number_field_valuation_eq_1 b
  have h_loc_21434 := s.integral_ideal_eq_1 b
  have h_loc_8833 := s.field_identity_eq_1 b h_loc_15494
  have h_loc_5949 := s.polynomial_valuation_eq b
  have h_loc_16487 := s.ideal_valuation_eq b
  have h_loc_17779 := s.valuation_ideal_compatibility b h_loc_5949 h_loc_16487
  have h_loc_20722 := s.dedekind_domain_eq_1 b h_loc_5949 h_loc_16487 h_loc_17779
  have h_loc_16876 := s.integral_valuation_eq_1 b
  have h_loc_13167 := s.valuation_integrality_eq b h_loc_5949 h_loc_17779 h_loc_20722 h_loc_16876
  have h_loc_1668 := s.field_compatibility_2 b h_loc_15494 h_loc_12076 h_loc_21434 h_loc_8833 h_loc_13167
  have h_loc_7819 := s.valuation_ideal_eq b h_loc_12076 h_loc_5572 h_loc_8833
  have h_loc_23125 := s.absolute_value_eq b h_loc_15494
  have h_loc_376 := s.ideal_ring_eq b h_loc_8833 h_loc_23125
  have h_loc_11758 := s.polynomial_ideal_eq b
  have h_loc_14167 := s.number_field_absolute_value_eq_1 b h_loc_8627 h_loc_12076 h_loc_8833
  have h_loc_4004 := s.absolute_value_compatibility_23 b h_loc_8627 h_loc_11758 h_loc_14167
  have h_loc_24609 := s.number_field_valuation_compatibility b
  have h_loc_20554 := s.geometric_valuation_eq b
  have h_loc_20600 := s.scheme_geometry_eq b
  have h_loc_5907 := s.geometric_valuation_eq_1 b
  have h_loc_7588 := s.valuation_geometry_eq b
  have h_loc_14516 := s.geometric_valuation_compatibility b
  have h_loc_13313 := s.scheme_geometry_compatibility b
  have h_loc_19777 := s.height_one_prime_eq b h_loc_1668 h_loc_20554 h_loc_20600 h_loc_5907
  have h_loc_25208 := s.dedekind_structure_eq b h_loc_15494 h_loc_5572 h_loc_8833 h_loc_20554 h_loc_7588 h_loc_14516 h_loc_13313
  have h_loc_8694 := s.ideal_valuation_compatibility b h_loc_15494 h_loc_20554
  have h_loc_14101 := s.dedekind_domain_compatibility b h_loc_15494 h_loc_20554
  have values' := s.valuation_ideal_identity b h_loc_15494 h_loc_20554
  have h_loc_22558 := s.intermediate_field_polynomial_eq b h_loc_8627 h_loc_20554 h_loc_8694 h_loc_14101
  have h_loc_4237 := s.polynomial_field_eq b h_loc_7819 h_loc_376 h_loc_8627 h_loc_4004 h_loc_20554 h_loc_19777
    h_loc_25208
  have h_loc_23128 := s.ideal_valuation_identity b h_loc_12076 h_loc_25208 h_loc_4237
  ⟨h_loc_8694, h_loc_14101, values', h_loc_22558, h_loc_4237, h_loc_23128, h_loc_24609⟩

end w_arith.SmoothCurve_1
