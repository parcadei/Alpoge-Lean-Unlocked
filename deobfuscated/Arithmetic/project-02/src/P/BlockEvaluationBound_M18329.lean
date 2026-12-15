import P.IntegralZeroSetBounds_M73250

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

theorem block_evaluation_bound
    (valuation_extension_holds_3 : valuation_descent_condition_15) (valuation_extension_condition_holds_14 : valuation_extension_condition_18) (valuation_restriction_condition_holds_7 : valuation_restriction_condition_17) (valuation_field_extension_holds : valuation_field_extension_1) (valuation_compatibility_condition_holds : valuation_compatibility_condition_16)
    (valuation_symmetry_of_frame : valuation_prolongation_condition) (valuation_ring_extension_condition_holds : valuation_ring_extension_condition) (valuation_frame_of_matrix : residue_field_extension_condition) (prime_ideal_step_has_independent_columns : has_independent_columns)
    (valuation_relation_of_mem_ker : bounded_embedding_agreement_condition) (valuation_estimate_of_growth : ramification_index_condition) (dedekind_condition_of_valuation : matrix_row_condition_of_dedekind) (valuation_bound_of_height : valuation_fiber_condition) (modular_reduction_condition_holds_1 : normalized_moments_of_invariant_spans)
    (valuation_specialization_condition_holds_1 : valuation_specialization_condition_12) (prime_polynomial_of_matrix : valuation_level_of_normal_level_subgroup) (valuation_of_projective_relations : valuation_uniformizer_condition) (valuation_integrality_condition_holds : valuation_integrality_condition_25)
    (finite_valuation_span_tests : subobject_modular_independence_condition) (valuation_tower_compatibility : valuation_degree_condition_2) (valuation_trace_of_wronskian_bound : valuation_trace_condition) (valuation_independence_bound : valuation_norm_condition_7) (valuation_base_change_holds : valuation_base_change_condition_5)
    (valuation_descent_condition_holds_1 : valuation_descent_condition_7) (valuation_lifting_condition_holds_3 : valuation_lifting_condition_8) (field_family_of_valuation : arithmetic_valuation_condition_1) (valuation_intermediate_field_condition_holds : valuation_intermediate_field_condition) :
    NormalLevelSubgroup → DiscriminantErrorHypotheses := fun k =>
  have h_loc_4107 : DominatedFunctional := valuation_extension_holds_3 k
  have h_loc_17927 : valuation_extension_condition_24 := valuation_extension_condition_holds_14 k
  have h_loc_19244 : ValuationRingParametrization := valuation_restriction_condition_holds_7 k
  have h_loc_11925 : valuation_tuple_compatibility := valuation_field_extension_holds k h_loc_4107 h_loc_17927 h_loc_19244
  have h_loc_12732 : zero_set_valuation_restriction_condition := valuation_compatibility_condition_holds k h_loc_19244
  have h_loc_4193 : valuation_extension_hypothesis_2 := valuation_symmetry_of_frame k h_loc_19244 h_loc_12732
  have h_loc_24279 : valuation_restriction_hypothesis_1 := valuation_ring_extension_condition_holds k h_loc_19244 h_loc_12732
  have h_loc_23086 : valuation_restriction_condition_1 := valuation_frame_of_matrix k h_loc_19244 h_loc_12732
  have h_loc_17192 : polynomial_direction_condition_2 := prime_ideal_step_has_independent_columns k h_loc_19244 h_loc_12732
  have h_loc_3149 : bounded_embedding_agreement := valuation_relation_of_mem_ker
  have h_loc_9926 : local_factors_eventual_exponent_bound := valuation_estimate_of_growth k h_loc_24279 h_loc_17192 h_loc_3149
  have h_loc_2915 : matrix_row_condition := dedekind_condition_of_valuation k h_loc_19244 h_loc_12732 h_loc_4193 h_loc_24279
  have h_loc_13913 : valued_subfield_condition_5 := valuation_bound_of_height k h_loc_19244 h_loc_12732 h_loc_2915
  have h_loc_17748 : NormalizedMomentBounds := modular_reduction_condition_holds_1 k h_loc_19244 h_loc_12732 h_loc_4193 h_loc_2915
  have h_loc_12065 : intermediate_field_valuation_extension_1 := valuation_specialization_condition_holds_1 k h_loc_19244 h_loc_12732 h_loc_17748
  have h_loc_10260 : valuation_level_condition := prime_polynomial_of_matrix k
  have h_loc_22844 : valuation_field_restriction := valuation_of_projective_relations k
  have h_loc_15399 : eventual_finite_unit_coeff_spanning := valuation_integrality_condition_holds k h_loc_22844
  have h_loc_12715 : IntegralZeroSetBounds := finite_valuation_span_tests
  have h_loc_6350 : smooth_homogeneous_presentation_in_tower := valuation_tower_compatibility k
  have h_loc_9009 : valuation_field_compatibility_3 := valuation_trace_of_wronskian_bound k
  have h_loc_4370 : SeparatedCriticalValues := valuation_independence_bound k h_loc_9009
  have h_loc_23101 : valuation_field_boundedness := valuation_base_change_holds k h_loc_19244
  have h_loc_3441 : valuation_tower_condition_1 := valuation_descent_condition_holds_1 k h_loc_23101
  have h_loc_7768 : intermediate_valuation_bound := valuation_lifting_condition_holds_3 k h_loc_9009 h_loc_23101
  have h_loc_10189 : number_field_valuation_hypothesis_5 := field_family_of_valuation k h_loc_6350 h_loc_3441 h_loc_7768
  have h_loc_23449 : SamePowerClasses := valuation_intermediate_field_condition_holds k h_loc_4107 h_loc_10260 h_loc_22844
  ⟨h_loc_4107, h_loc_19244, h_loc_11925, h_loc_12732, h_loc_4193, h_loc_24279, h_loc_23086, h_loc_17192, h_loc_9926, h_loc_2915, h_loc_13913, h_loc_17748,
  h_loc_12065, h_loc_10260, h_loc_22844, h_loc_15399, h_loc_12715, h_loc_6350, h_loc_9009, h_loc_4370, h_loc_23101, h_loc_3441, h_loc_7768,
  h_loc_10189, h_loc_23449⟩

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
