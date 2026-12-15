import P.NormalLevelSubgroup_M70914

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

theorem block_evaluation_bound (h_arg_6219 : arithmetic_elimination_condition_1) (h_arg_8136 : valued_extension_of_common_scaled_family) (h_arg_3833 : polynomial_valuation_bound_11) (h_arg_14077 : coefficient_valuation_bound_1)
    (h_arg_11210 : leading_coefficient_valuation_bound) (h_arg_12276 : constant_term_valuation_bound) (h_arg_1238 : root_valuation_bound)
    (h_arg_13576 : valued_intermediate_field_of_residue_comparison) (h_arg_7610 : differential_regularity_of_level_hypotheses) (h_loc_17401 : evaluation_valuation_bound) (polynomial_witness_condition_holds : polynomial_witness_of_weight_and_ring) (h_arg_1641 : derivative_valuation_bound)
    (h_arg_960 : discriminant_valuation_bound_1) (h_arg_4668 : resultant_valuation_bound) (h_arg_14253 : polynomial_valuation_condition_28) (h_arg_6179 : valued_polynomial_condition_7) (h_arg_6492 : residue_set_of_interpolation_and_comparison)
    (h_arg_3646 : polynomial_integrality_condition_1) (h_arg_12547 : integral_root_condition) (h_arg_5517 : polynomial_valuation_condition_40) (h_arg_4188 : integral_coefficient_condition_4)
    (h_arg_2122 : polynomial_lifting_condition_1) (h_mem_1899 : polynomial_degree_bound_15) (h_arg_5856 : reduction_degree_condition) (h_arg_13033 : reduction_root_condition)
    (h_arg_9190 : simple_root_condition) (h_loc_17748 : normalized_moments_of_invariant_spans) (h_arg_10300 : polynomial_valuation_condition_27) (h_arg_10393 : polynomial_valuation_condition_41)
    (h_arg_6079 : root_lifting_condition) (h_loc_16875 : polynomial_valuation_condition_17) (h_arg_11306 : root_separation_condition) (h_arg_2157 : polynomial_factor_condition)
    (h_arg_14004 : valued_polynomial_property) (h_arg_1977 : polynomial_divisibility_condition_1) (h_arg_4299 : polynomial_congruence_condition) (h_arg_11200 : polynomial_reduction_condition_12)
    (h_arg_10626 : polynomial_approximation_condition_8) (h_arg_8884 : polynomial_vanishing_condition_14) (h_arg_10697 : polynomial_multiplicity_condition_2) (h_arg_13204 : valuation_polygon_condition)
    (h_arg_6480 : polynomial_normalization_condition_1) (h_loc_3553 : polynomial_pair_of_gauss_factorization) (h_arg_6475 : polynomial_valuation_reduction) (h_arg_13840 : polynomial_valuation_bound_1)
    (h_arg_1338 : polynomial_specialization_condition_42) (h_arg_2703 : polynomial_extension_condition_1) (h_loc_23824 : valuation_frame_condition_1) (h_arg_7845 : polynomial_trace_condition)
    (h_arg_6801 : polynomial_valuation_criterion_9) (h_arg_2845 : polynomial_norm_condition) (h_arg_5849 : valued_polynomial_condition) (h_arg_10286 : dedekind_condition_of_valuation_restriction)
    (h_loc_8475 : submodule_group_condition_2) (h_arg_14317 : Bou_101) (h_arg_8385 : ValuationNormMeanHypotheses) (h_arg_2266 : GaussSumFactorizationData)
    (h_arg_1588 : binary_polynomial_rational_region) (h_arg_4847 : DifferentialExactness) (h_arg_1436 : differential_exactness_valuation_condition) (h_arg_3177 : binary_polynomial_value_condition) (h_arg_3561 : differential_exactness_valuation_condition_1)
    (h_arg_9169 : Positivity_1) : ApproximateInvariantBounds :=
  have h_loc_6910 : RelatedMatrixImages := h_arg_6219
  have h_loc_17099 : Inter := h_arg_8136
  have h_loc_4387 : polynomial_valuation_condition_1 := h_arg_3833
  have h_loc_18433 : valued_family_tensor_product := h_arg_14077
  have h_loc_16138 : polynomial_valuation_condition_4 := h_arg_11210 h_loc_18433
  have h_loc_9549 : root_valuation_bound_1 := h_arg_12276 h_arg_8385 h_loc_18433 h_loc_16138
  have h_loc_4994 : analytic_family_exp_rescaling := h_arg_1238 h_arg_8385
  have h_loc_15678 : pair_of_inter_by_repetition := h_arg_13576 h_arg_8385
  have h_loc_15636 : directional_derivative_nonneg_criterion := h_arg_7610
  have h_loc_13983 : polynomial_variable_condition_1 := h_loc_17401
  have h_loc_10385 : complex_coordinate_relation_1 := polynomial_witness_condition_holds
  have h_loc_16818 : polynomial_valuation_bound_2 := h_arg_1641
  have h_loc_7401 : coefficient_valuation_condition_1 := h_arg_960 h_loc_10385
  have h_loc_14322 : NormalLevelSubgroup := h_arg_4668 h_arg_14317
  have h_loc_9754 : valuation_polynomial_condition_3 := h_arg_14253 h_arg_14317
  have h_loc_21045 : analytic_set_comparison := h_arg_6179 h_arg_14317 h_loc_14322 h_loc_9754 h_loc_13983
  have h_loc_20424 : zmod_finset_condition := h_arg_6492 h_arg_14317 h_loc_17099 h_loc_21045
  have h_loc_10775 : coefficient_valuation_bound := h_arg_3646 h_arg_14317 h_loc_14322
  have h_loc_20669 : coefficient_valuation_comparison := h_arg_12547 h_arg_14317 h_loc_14322 h_loc_9754 h_loc_13983
  have h_loc_21042 : root_valuation_comparison := h_arg_5517 h_arg_14317 h_loc_14322 h_loc_6910 h_loc_17099 h_loc_21045 h_loc_20669
  have h_loc_12306 : evaluation_valuation_condition_1 := h_arg_4188 h_arg_14317 h_loc_14322 h_loc_6910
  have h_loc_19030 : evaluation_valuation_bound_1 := h_arg_2122 h_arg_14317 h_loc_9754
  have h_loc_3469 : quadruple_pair_condition := h_mem_1899 h_arg_14317 h_loc_19030
  have h_loc_3472 : place_transport_fixing_four_places := h_arg_5856 h_arg_14317 h_loc_14322 h_loc_9754
  have h_loc_17725 : support_coeff_mem_filtration := h_arg_13033 h_arg_14317 h_loc_14322 h_loc_9754 h_loc_13983
  have h_loc_9769 : product_valuation_condition := h_arg_9190 h_arg_14317 h_loc_14322 h_loc_6910 h_loc_3472 h_loc_17725
  have h_loc_1066 : NormalizedMomentBounds := h_loc_17748 h_arg_14317 h_loc_14322
  have h_loc_443 : polynomial_valuation_comparison_1 := h_arg_10300 h_arg_14317
  have h_loc_17869 : level_subgroup_polynomial_valuation_condition := h_arg_10393 h_arg_14317 h_loc_9754
  have h_loc_14379 : polynomial_valuation_bound_9 := h_arg_6079 h_arg_14317 h_loc_17869
  have h_loc_7977 : FinitePlaceAffineData := h_loc_16875 h_arg_14317 h_loc_14322 h_loc_17869 h_loc_14379
  have h_loc_16801 : place_bound_iff_iterated_deriv_sums_zero := h_arg_11306 h_arg_14317 h_loc_9754 h_loc_17869
  have h_loc_22784 : factor_valuation_condition := h_arg_2157 h_arg_14317 h_loc_17869 h_loc_14379 h_loc_16801
  have h_loc_5397 : polynomial_value_valuation_bound := h_arg_14004
  have h_loc_14313 : polynomial_valuation_estimate := h_arg_1977 h_arg_14317 h_loc_14322 h_loc_10775 h_loc_17869 h_loc_14379 h_loc_16801 h_loc_22784 h_loc_5397
  have h_loc_6299 : factor_valuation_bound := h_arg_4299 h_arg_14317 h_loc_14322 h_loc_6910 h_loc_13983 h_loc_17869 h_loc_14379
  have h_loc_4194 : evaluation_valuation_comparison := h_arg_11200 h_arg_14317 h_loc_9754
  have h_loc_6731 : has_valuation_pullback_bounds := h_arg_10626 h_arg_14317 h_loc_9754 h_loc_3469 h_loc_17869 h_loc_7977
  have h_loc_10589 : polynomial_valuation_extension_4 := h_arg_8884 h_arg_14317 h_loc_14322 h_loc_17869 h_loc_14379 h_loc_16801 h_loc_4194 h_loc_6731
  have h_loc_14548 : polynomial_valuation_compatibility_1 := h_arg_10697 h_arg_14317 h_loc_20424 h_loc_17869 h_loc_14379 h_loc_16801 h_loc_6299 h_loc_10589
  have h_loc_11245 : polynomial_valuation_control := h_arg_13204 h_loc_443 h_loc_7977 h_loc_14548 h_loc_12306 h_loc_14313 h_loc_21042
  have h_loc_3492 : valued_polynomial_criterion := h_arg_6480 h_arg_2266 h_arg_4847 h_loc_13983
  have h_loc_23555 : integer_polynomial_pair_condition := h_loc_3553 h_arg_14317 h_arg_8385 h_arg_2266 h_arg_4847
  have h_loc_10614 : product_valuation_bound := h_arg_6475 h_arg_14317 h_arg_2266 h_arg_1588 h_loc_13983 h_loc_16818 h_loc_7401
  have h_loc_24875 : root_valuation_condition := h_arg_13840 h_arg_14317 h_arg_2266 h_loc_23555
  have h_loc_13038 : factor_valuation_comparison := h_arg_1338 h_arg_2266 h_loc_4994 h_loc_9769 h_loc_3492 h_loc_23555 h_loc_24875
  have h_loc_5226 : product_valuation_comparison := h_arg_2703 h_arg_14317 h_arg_2266 h_loc_1066
  have h_loc_6037 : local_coordinates_polynomial_valuation_bound := h_loc_23824 h_arg_14317 h_arg_2266 h_loc_4387 h_loc_23555 h_loc_5226
  have h_loc_7193 : admissible_sequence_family := h_arg_7845 h_arg_8385 h_arg_4847 h_loc_16138 h_loc_3492 h_loc_23555
  have h_loc_5524 : valued_polynomial_condition_3 := h_arg_6801 h_arg_2266 h_loc_10614 h_loc_6037
  have h_loc_7440 : polynomial_valuation_normalization := h_arg_2845 h_loc_23555 h_loc_13038 h_loc_6037
  have h_loc_8217 : polynomial_valuation_restriction := h_arg_5849 h_arg_2266 h_loc_7193 h_loc_5524 h_loc_7440
  have h_loc_953 : absolute_value_sum_dedekind_condition :=
    h_arg_10286 h_arg_14317 h_arg_8385 h_arg_1436 h_loc_17099 h_loc_16138 h_loc_9549 h_loc_15678 h_loc_8217
  h_loc_8475 h_arg_3177 h_arg_3561 h_arg_9169 h_loc_11245 h_loc_953 h_loc_15636

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
