import P.GradedCoefficientSystem_M40050

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

theorem direction_condition_of_independent_columns (l1 : linear_map_closure_and_trace_laws) (exists_square_decomposition_of_quartic : endomorphism_pairing_of_trace_laws) (exi_119 : independent_row_condition) (exists_affine_fourth_power_repr : analytic_derivative_of_normal_level_subgroup) (count_le_succ_height_mul_pi : independent_column_condition)
    (height_succ_le_pow_two : number_field_uniformity_1) (base_le_threshold : corrected_weight_of_matrix_independence) (h_loc_10482 : has_independent_columns) : polynomial_direction_condition_2 :=
  have co := exists_affine_fourth_power_repr l1 (exists_square_decomposition_of_quartic l1) exi_119
  h_loc_10482 exi_119 co (count_le_succ_height_mul_pi exi_119 co) (base_le_threshold l1 exi_119 height_succ_le_pow_two)

theorem binary_value_of_interpolation (h1 : integral_matrix_condition_31) (h2 : integral_dependence_condition_2) (h3 : integral_closure_condition_1) (shifted_commutator_sandwich_eq_zero : integral_matrix_condition_of_interpolation) (mul_106 : derivation_pairing_of_matrix_conditions)
    (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : integral_matrix_lifting) (scaled_product_le_scaled_sq : integral_matrix_factorization) (connected_invariant_open_comparison : binary_value_condition_of_matrix_bounds) (c : Bou_101) : binary_polynomial_value_condition :=
  have lo := h3 c (h1 c) (h2 c)
  have translated_coordinate_estimate := shifted_commutator_sandwich_eq_zero c (h1 c) lo
  connected_invariant_open_comparison c (h1 c) (h2 c) translated_coordinate_estimate (mul_106 c (h1 c) (h2 c) lo translated_coordinate_estimate) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection c (h1 c) (h2 c) lo translated_coordinate_estimate) (scaled_product_le_scaled_sq c (h1 c) lo translated_coordinate_estimate)

theorem block_evaluation_bound (l1 : linear_map_closure_and_trace_laws) (exists_square_decomposition_of_quartic : endomorphism_pairing_of_trace_laws) (exi_119 : independent_row_condition) (exists_affine_fourth_power_repr : analytic_derivative_of_normal_level_subgroup) (count_le_succ_height_mul_pi : independent_column_condition)
    (height_succ_le_pow_two : number_field_uniformity_1) (base_le_threshold : corrected_weight_of_matrix_independence) (h_loc_10482 : has_independent_columns) (polynomial_continuity_2 : matrix_rank_criterion) (h1 : integral_matrix_condition_31) (h2 : integral_dependence_condition_2)
    (h3 : integral_closure_condition_1) (h4 : integral_matrix_invertibility_condition) (h5 : matrix_integrality_condition_3) (abv_100 : integral_matrix_normal_form_condition) (h7 : integrality_condition_4) (h_loc_9582 : admissibility_hypothesis)
    (h_loc_102 : integral_matrix_condition_2) (shifted_commutator_sandwich_eq_zero : integral_matrix_condition_of_interpolation) (mul_106 : derivation_pairing_of_matrix_conditions) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : integral_matrix_lifting) (scaled_product_le_scaled_sq : integral_matrix_factorization) (connected_invariant_open_comparison : binary_value_condition_of_matrix_bounds)
    (s1 : integral_matrix_entry_bound) (s2 : integral_matrix_norm_bound) (mul_vec_eq_zero_of_det_ne_zero : integral_matrix_criterion_7) (m1 : integral_matrix_comparison) (dot_product_singleton_words : integral_matrix_condition_22) (ad_cube_apply_eq_ad_apply : finite_submodule_hypothesis)
    (number_field_polynomial_data_2 : integral_matrix_condition_3) (core_condition_22 : period_witness_of_valuation_norm_mean) (linear_independence_eq : integral_matrix_condition_7) (analytic_compatibility : integral_matrix_condition_29) (number_field_eq : integral_matrix_height_bound) (algebra_identity_eq_1 : modular_basis_lifting_condition)
    (exponent_condition : integral_matrix_degree_bound) (card_budget_le : integral_matrix_coefficient_bound_1) (height_mul_size_le : integral_matrix_condition_16) (g1 : integral_matrix_bound_3) (g2 : integral_matrix_condition_21) (lift_compatibility_of_intertwining : boundary_flag_growth_of_matrix_lifting)
    (level_subgroup_of_matrix_and_polynomial : integral_matrix_size_bound) (polynomial_bound_of_joint_filtration : theta_embedding_of_polynomial_pair) (determinant_bounds_of_local_subgroups : modular_independence_condition_2) (continuous_polynomial_of_lie_reduction : integral_matrix_uniform_bound) (c : Bou_101) (a : ValuationNormMeanHypotheses)
    (m : GaussSumFactorizationData) (f : DifferentialExactness) (r : intermediate_valuation_condition_4) (b : differential_exactness_valuation_condition) (n : simultaneous_model_existence_condition) (s : exists_integral_projective_local_section) :
    binary_polynomial_value_condition ∧ polynomial_pair_condition_1 ∧ boundary_flag_growth_condition ∧ differential_exactness_valuation_condition_1 :=
  have v := direction_condition_of_independent_columns l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr count_le_succ_height_mul_pi height_succ_le_pow_two base_le_threshold h_loc_10482
  have p := binary_value_of_interpolation h1 h2 h3 shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison c
  have co := h1 c
  have la := h2 c
  have lo := h3 c co la
  have cs := h4 c co la lo
  have cartan_sum_bracket_generators := abv_100 c co lo
  have translated_coordinate_estimate := shifted_commutator_sandwich_eq_zero c co lo
  have partial_derivative_relations := m1 c a m f
  have rc := dot_product_singleton_words c m f co partial_derivative_relations
  have pow_100 := ad_cube_apply_eq_ad_apply c m f la partial_derivative_relations
  have cusp_norm_bounds := number_field_polynomial_data_2 c m co lo partial_derivative_relations rc pow_100
  have rel_index_eq_map_mul_ker := analytic_compatibility c co la lo partial_derivative_relations rc cusp_norm_bounds (core_condition_22 a) (linear_independence_eq c m f r co la lo partial_derivative_relations rc)
  have lt := card_budget_le cartan_sum_bracket_generators (mul_vec_eq_zero_of_det_ne_zero c co la v (s1 cs) (s2 c m)) partial_derivative_relations cusp_norm_bounds rel_index_eq_map_mul_ker (number_field_eq c m f r co partial_derivative_relations rc) (algebra_identity_eq_1 m f partial_derivative_relations)
    (exponent_condition c f co lo partial_derivative_relations rc pow_100 cusp_norm_bounds)
  ⟨p, g2 c a, lift_compatibility_of_intertwining a n p (g2 c a) (height_mul_size_le c m f co lo translated_coordinate_estimate (mul_106 c co la lo translated_coordinate_estimate) partial_derivative_relations rc pow_100 cusp_norm_bounds rel_index_eq_map_mul_ker) (g1 c a m f b),
    continuous_polynomial_of_lie_reduction a s b (level_subgroup_of_matrix_and_polynomial c a) (determinant_bounds_of_local_subgroups c a m b la lo cartan_sum_bracket_generators (h_loc_9582 c co la (h7 c co lo) (h5 c co la v cs)) (h_loc_102 c co polynomial_continuity_2) lt
      (polynomial_bound_of_joint_filtration c (g2 c a)))⟩

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
