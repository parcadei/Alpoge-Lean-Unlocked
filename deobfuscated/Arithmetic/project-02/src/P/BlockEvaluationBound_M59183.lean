import P.AdmissibleSubobjectAction_M14858

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

theorem block_evaluation_bound (h_arg_9528 : modular_independence_hypothesis_1) (h_arg_6262 : modular_independence_transfer) (h_arg_862 : modular_span_hypothesis) (h_arg_13462 : modular_rank_bound)
    (h_arg_442 : modular_dimension_condition) (h_arg_4135 : modular_independence_reduction_2) (h_loc_12715 : subobject_modular_independence_condition) (h_arg_12662 : modular_basis_hypothesis) (h_loc_10639 : modular_rank_bound_1)
    (h_arg_4449 : modular_linear_independence_condition_1) (h_arg_209 : modular_generator_bound) (h_arg_13503 : modular_independence_of_admissible_action) (h_arg_4782 : frame_bounds_of_action_and_independence) (h_arg_11699 : modular_dependence_criterion)
    (h_arg_12382 : modular_coefficient_bound) (h_arg_9203 : modular_kernel_condition) (h_arg_10730 : modular_image_condition_1) (h_arg_4399 : modular_injectivity_criterion)
    (h_arg_14534 : modular_family_condition_2) (h_loc_693 : counting_scale_bounds_of_card_bounds) (h_loc_1864 : residue_ring_linear_independence_condition) (h_loc_17748 : normalized_moments_of_invariant_spans) (h_arg_3148 : modular_generator_bound_1)
    (h_arg_10927 : scheme_setting_of_growth_and_differentials) (h_arg_6483 : modular_surjectivity_criterion) (h_arg_12379 : modular_family_bound) (h_arg_10591 : modular_subspace_condition)
    (h_loc_3424 : modular_independence_condition_2) (h_arg_318 : parameter_control_of_graded_coefficients) (h_arg_10127 : modular_quotient_condition) (h_loc_18763 : bounded_embedding_set_of_rank_conditions) (h_arg_3528 : modular_linear_map_condition)
    (h_arg_10198 : modular_matrix_rank_condition) (h_arg_6040 : modular_determinant_criterion) (h_arg_9833 : modular_basis_extension) (h_arg_3346 : modular_linear_independence_condition) (h_arg_4063 : modular_span_bound)
    (h_loc_3553 : polynomial_pair_of_gauss_factorization) (h_arg_5905 : modular_kernel_of_gauss_factorization) (h_arg_12248 : modular_lift_condition) (h_loc_1482 : modular_basis_lifting_condition)
    (h_arg_6837 : modular_cardinality_bound) (h_arg_6234 : modular_independent_subset_condition) (h_arg_4875 : modular_independence_criterion_2) (h_loc_21729 : modular_linear_combination_bound) (h_loc_545 : modular_independence_hypothesis)
    (h_arg_5725 : modular_coordinate_condition_1) (h_loc_7245 : indexed_configuration_of_discriminant_error) (h_arg_9821 : modular_nonvanishing_condition) (h_arg_14082 : modular_basis_cardinality) (h_exists_166 : modular_independence_reduction_3)
    (h_loc_11122 : weightless_point_mass_of_valuation_norm_mean) (h_arg_10819 : linear_independence_mod_condition) (h_arg_11702 : integral_growth_transfer) (h_loc_10044 : intermediate_field_integrality_27) (c : Bou_101)
    (a : ValuationNormMeanHypotheses) (m : GaussSumFactorizationData) (ist_101 : presentation_parameter_condition) (ite_101 : exists_integral_projective_local_section) (ite_102 : DifferentialExactness) (fou_104 : differential_exactness_valuation_condition)
    (iterate_five_apply : binary_polynomial_value_condition) (iterate_six_apply : boundary_flag_growth_condition) (mul_le_two_pow : polynomial_pair_condition_1) (parameter_product_le_degree_1 : differential_exactness_valuation_condition_1) (one_le_gamma_right : Positivity_1) (gamma_le_two_pow : ApproximateInvariantBounds) : Count_1 :=
  have h_loc_12724 : eigenspace_rank_and_decomposition_laws := h_arg_9528
  have h_loc_15588 : modular_independence_condition_3 := h_arg_6262 h_loc_12724
  have h_loc_24103 : modular_span_condition := h_arg_862
  have h_loc_11271 : modular_rank_condition := h_arg_13462 h_loc_12724
  have h_loc_1894 : ResidueMeasureFamily := h_arg_442 h_loc_12724 h_loc_24103 h_loc_11271
  have h_loc_21984 : WeightedSequenceRelations := h_arg_4135 h_loc_12724 h_loc_1894
  have h_loc_5873 : IntegralZeroSetBounds := h_loc_12715
  have h_loc_7664 : modular_basis_condition := h_arg_12662
  have h_loc_6555 : FinitePrefixPermutation := h_loc_10639 c
  have h_loc_12203 : AdmissibleSubobjectAction := h_arg_4449 c h_loc_6555
  have h_loc_3378 : boundary_flag_condition := h_arg_209 c h_loc_12203
  have h_loc_10974 : finite_order_automorphism_hurwitz_formula := h_arg_13503 c h_loc_12203
  have h_loc_5283 : FunctionFieldFrameBounds := h_arg_4782 h_loc_12203 h_loc_10974
  have h_loc_6420 : complex_matrix_condition_4 := h_arg_11699 h_loc_12203 h_loc_10974
  have h_loc_535 : divisor_frame_order_le_sixteen_mul_degree := h_arg_12382 h_loc_12203 h_loc_5283 h_loc_6420
  have h_loc_11975 : zmod_linear_independence_condition := h_arg_9203 h_loc_12203 h_loc_5283 h_loc_6420
  have h_loc_8908 : place_order_independence_and_dimension := h_arg_10730 c
  have h_loc_4711 : periodic_pullback_rank_and_weights := h_arg_4399 c h_loc_6555 h_loc_12203
  have h_loc_8840 : divisor_frame_order_rank_bound := h_arg_14534 c h_loc_6555 h_loc_12203 h_loc_10974 h_loc_8908 h_loc_4711
  have h_loc_2630 : CountingScaleBounds := h_loc_693 h_loc_12724 h_loc_5873 h_loc_535 h_loc_4711 h_loc_8840
  have h_loc_23277 : ideal_growth_bound := h_loc_1864 c h_loc_8908 h_loc_4711
  have h_loc_21755 : NormalizedMomentBounds := h_loc_17748 c h_loc_12724 h_loc_12203 h_loc_8908 h_loc_4711
  have h_loc_13375 : PolynomialIdentityWitness := h_arg_3148 h_loc_7664 h_loc_12203 h_loc_3378 h_loc_11975 h_loc_23277 h_loc_21755
  have h_loc_1711 : SchemeSetting_1 := h_arg_10927 c h_loc_12203
  have h_loc_16626 : modular_reduction_condition_1 := h_arg_6483 c
  have h_loc_13407 : modular_independence_condition := h_arg_12379 c m.skel h_loc_12203
  have h_loc_24508 : periodic_section_action_and_fiber_compatibility := h_arg_10591 c m.skel h_loc_6555 h_loc_13407
  have modular_independence : GradedCoefficientSystem := h_loc_3424 c m.skel h_loc_1711 h_loc_16626
  have h_loc_8986 : ParameterFamilyControl := h_arg_318 m.skel h_loc_12724 h_loc_15588 h_loc_1894 h_loc_21984 h_loc_4711 h_loc_2630 h_loc_13407 h_loc_24508
    modular_independence
  have h_loc_20626 : paired_etale_solution_product_relations := h_arg_10127 m.skel h_loc_12203 h_loc_1711 h_loc_13407
  have h_loc_21746 : bounded_embedding_set := h_loc_18763 m.skel h_loc_12203 h_loc_3378 h_loc_535 h_loc_13407 h_loc_20626
  have h_loc_17222 : modular_lift_condition_1 := h_arg_3528 m.skel h_loc_12203 h_loc_13375 h_loc_13407 h_loc_8986 h_loc_20626 h_loc_21746
  have h_loc_6627 : specialization_criterion := h_arg_10198 m.skel
  have h_loc_24280 : modular_relation_condition := h_arg_6040 m.skel
  have h_loc_11689 : PrincipalPartBasis := h_arg_9833 m.skel h_loc_13407 h_loc_8986 h_loc_21746 h_loc_17222 h_loc_6627 h_loc_24280
  have h_loc_21175 : modular_dimension_condition_1 := h_arg_3346 c m
  have h_loc_16038 : automorphism_power_ratio_congruence := h_arg_4063 a
  have h_loc_13161 : integer_polynomial_pair_condition := h_loc_3553 c m
  have h_loc_16267 : modular_kernel_condition_1 := h_arg_5905 c m h_loc_12203
  have h_loc_3129 : cusp_norm_reduction_linearity := h_arg_12248 c m ite_102
  have residue_independence_1 : modular_residue_family_condition := h_loc_1482 a m ite_102 h_loc_3129
  have h_loc_4253 : modular_image_condition := h_arg_6837 m ist_101 h_loc_16038 h_loc_16267
  have h_loc_812 : modular_generator_condition := h_arg_6234 h_loc_12724 h_loc_16038 h_loc_3129 residue_independence_1
  have h_loc_24605 : modular_matrix_condition_5 := h_arg_4875 a m ite_101 parameter_product_le_degree_1 h_loc_24508 h_loc_8986 h_loc_11689 h_loc_21175 h_loc_16038 h_loc_13161 h_loc_4253 h_loc_812
  have h_loc_11339 : derivation_maps_subring_into_valuation_ring := h_loc_21729 c a fou_104
  have h_loc_19133 : field_extension_and_tuple_algebraicity := h_loc_545 a fou_104
  have h_loc_17534 : modular_coordinate_condition := h_arg_5725 c a
  have valuation_restriction_condition_15 : indexed_configuration := h_loc_7245 c
  have h_loc_2274 : derivation_bound_at_distinguished_element := h_arg_9821 c a valuation_restriction_condition_15
  have h_loc_11350 : derivation_place_condition := h_arg_14082 a iterate_five_apply iterate_six_apply mul_le_two_pow h_loc_2274
  have h_loc_18672 : elimination_value := h_exists_166 c iterate_five_apply valuation_restriction_condition_15
  have h_loc_4266 : WeightlessPointMass := h_loc_11122 a valuation_restriction_condition_15 h_loc_2274 h_loc_11350 h_loc_18672
  have h_loc_11682 : local_derivation_defect_bounds := h_arg_10819 a h_loc_24605 h_loc_11339 h_loc_19133 h_loc_2274 h_loc_11350 h_loc_4266
  have h_loc_15394 : integral_field_extension_condition_2 := h_arg_11702 a
  h_loc_10044 a fou_104 parameter_product_le_degree_1 one_le_gamma_right gamma_le_two_pow h_loc_17534 h_loc_11350 h_loc_18672 h_loc_11682 h_loc_15394

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
