import P.ContainsSpecialLinear_M70313

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

theorem block_evaluation_bound
    (h_arg_13527 : weight_cutout_valuation_extension_condition) (h_arg_1842 : valued_extension_of_normal_level_subgroup) (h_arg_1570 : polynomial_valuation_condition_17) (h_arg_1026 : valued_intermediate_field_extension) (h_arg_7683 : prime_power_condition_1) (h_arg_5125 : valued_intermediate_field_restriction)
    (h_arg_278 : valued_intermediate_field_compatibility) (subfield_valuation_condition : valuation_interpolation_condition) (h_arg_8366 : valued_intermediate_field_comparison) (h_arg_6991 : analytic_growth_requirement) (h_arg_6381 : adjoint_spectral_of_integral_extension)
    (h_loc_17050 : residue_matrix_relation) (h_arg_12218 : valued_intermediate_field_generation) (h_arg_2959 : number_field_valuation_comparison_2) (h_arg_691 : intermediate_derivation_condition) (h_loc_4266 : weightless_point_mass_of_valuation_norm_mean)
    (h_arg_3355 : valued_intermediate_field_separation) (h_arg_13455 : valued_intermediate_field_lifting) (h_arg_4058 : submodule_generation_bound) (h_loc_23277 : residue_ring_linear_independence_condition) (geometric_condition_3 : separated_basis_arithmetic_scheme_condition)
    (h_arg_14590 : uniform_polynomial_growth) (h_arg_12896 : four_term_growth_of_base) (h_arg_7060 : logarithmic_sum_bound) (h_arg_2930 : valued_intermediate_field_reduction) (h_arg_7423 : comparison_condition) (h_arg_14379 : valuation_field_hypothesis_1)
    (h_arg_11235 : integral_descent_condition_4) (h_arg_8627 : field_polynomial_system) (h_arg_7518 : prime_ideal_condition_of_finite_submodule) (h_arg_14729 : submodule_group_condition_2) (h_arg_500 : valued_intermediate_field_specialization)
    (h_arg_12651 : evaluation_height_bound_1) (h_arg_4060 : valued_intermediate_field_independence) (h_arg_9507 : intermediate_field_valuation_bound_24) (h_arg_4548 : valuation_condition_of_normal_level_subgroup) (h_arg_12390 : valued_intermediate_field_approximation)
    (h_arg_10610 : valued_intermediate_field_locality) (h_arg_12590 : valued_intermediate_field_finiteness) (h_arg_12388 : valued_intermediate_field_descent) (h_arg_8876 : valued_intermediate_field_existence) (h_arg_328 : analytic_differential_condition_38)
    (h_arg_12909 : lift_of_valuation_and_nonresonance) (h_arg_9402 : valued_intermediate_field_uniqueness) (h_arg_3264 : polynomial_equation_condition) (h_arg_5300 : admissibility_hypothesis) (h_arg_14133 : valued_intermediate_field_bound_1)
    (h_arg_4677 : differential_integral_compatibility_1) (h_arg_6104 : intermediate_polynomial_condition_11) (h_arg_11422 : intermediate_polynomial_extension) (h_arg_1382 : continuous_derivative_of_germ_embedding) (h_arg_9072 : intermediate_polynomial_restriction)
    (h_arg_2758 : absolute_value_valuation_agreement) (h_arg_13761 : intermediate_field_polynomial_property_8) (h_arg_7233 : complex_period_predicate) (h_arg_2694 : intermediate_polynomial_evaluation)
    (h_arg_7166 : submodule_condition) (h_arg_4348 : valuation_representation_condition) (h_arg_10865 : intermediate_polynomial_relation) (h_arg_9860 : intermediate_polynomial_generation) (h_arg_11673 : intermediate_field_integrality_27)
    (h_arg_10863 : intermediate_field_polynomial_condition_94) (h_arg_2778 : polynomial_adjoin_condition_2) (h_arg_11029 : polynomial_extension_property_2) (h_arg_14094 : intermediate_polynomial_independence) (h_arg_2360 : intermediate_polynomial_elimination)
    (h_arg_4165 : function_field_relation_condition) (h_arg_5965 : intermediate_polynomial_bound_5) :
    NormalLevelSubgroup → radial_contraction_quadratic_inequality → valuation_lifting_condition ∧ valuation_restriction_condition_13 := fun k h_arg_6280 => by
  have h_exists_155 : Base := ⟨k.has_100, k.valuation_group_data⟩
  have h_loc_16875 : FinitePlaceAffineData := h_arg_1570 h_exists_155
  have h_loc_19046 : WeightedRingFiltration := h_arg_13527 h_exists_155 h_loc_16875
  have h_loc_845 : siegel_family_valued_extension_condition := h_arg_1842 h_exists_155 h_loc_19046
  have h_loc_3291 : unit_ball_sum_decomposition := h_arg_1026 h_exists_155
  have h_loc_23754 : norm_preserving_triangular_lifts := h_arg_7683 h_exists_155
  have h_loc_21459 : nonzero_element_with_shifted_bounds := h_arg_5125 h_exists_155
  have h_loc_16441 : restriction_of_valuations_condition := h_arg_278 h_exists_155
  have h_loc_587 : root_relation_place_condition := subfield_valuation_condition h_exists_155
  have h_loc_22943 : common_nonzero_vector_of_positive_height := h_arg_8366 h_exists_155 h_loc_21459 h_loc_16441
  have h_loc_17720 : radical_certificate_analytic_growth := h_arg_6991
  have h_loc_667 : MatrixSplittingConditions := h_arg_6381
  have hSub : Sub := h_loc_17050
  have h_loc_4211 : valuative_field_condition := h_arg_12218 hSub
  have h_loc_9818 : Fra_100 := h_arg_2959
  have h_loc_23525 : monomial_coefficient_condition := h_arg_691 h_loc_9818
  have h_loc_11122 : WeightlessPointMass := h_loc_4266 h_loc_9818
  have h_loc_19180 : valuation_extension_law := h_arg_3355
  have h_loc_1646 : effective_form_of_valuation_polynomial := h_arg_13455
  have h_loc_2987 : subfield_valuation_condition_1 := h_arg_4058 h_loc_4211 h_loc_9818
  have h_loc_1864 : ideal_growth_bound := h_loc_23277
  have h_loc_16887 : SeparatingFormFamily := geometric_condition_3 h_exists_155
  have h_loc_13585 : four_term_growth_condition := h_arg_12896 h_exists_155
  have h_loc_24243 : IntegralMatrixHypotheses := h_arg_2930 h_exists_155
  have h_loc_10133 : field_extension_parameter_condition := h_arg_7423 h_exists_155
  have formHeight_1 : CommonFormallyEtaleHypersurfaceChart := h_arg_14590 h_exists_155 h_loc_16887 h_loc_10133
  have h_loc_10724 : Local_1 := h_arg_7060 h_exists_155 h_loc_16441 h_loc_10133 h_loc_13585
  have h_loc_21843 : Num_100 := h_arg_14379 h_exists_155 h_loc_587 h_loc_10133
  have h_loc_17405 : EquivariantVectorCovectorFamily := h_arg_11235 h_exists_155 h_loc_10133 h_loc_13585 h_loc_21843
  have h_loc_2037 : intermediate_field_polynomial_condition_10 := h_arg_8627 h_exists_155 h_loc_10133
  have h_loc_4534 : ring_prime_ideal_condition := h_arg_7518 h_exists_155 h_loc_16441
  have h_loc_8475 : ApproximateInvariantBounds := h_arg_14729 h_exists_155 h_loc_16875 h_loc_24243 h_loc_10133 h_loc_10724 h_loc_2037 h_loc_4534
  have h_loc_14070 : weighted_subspace_height_lower_bound := h_arg_500 h_exists_155 h_loc_16875 h_loc_24243 h_loc_10133 h_loc_4534
  have h_loc_1522 : FixedDegree_1 := h_arg_12651 h_exists_155 h_loc_10133 h_loc_10724 h_loc_17405 h_loc_14070
  have h_loc_4360 : valued_field_embedding_condition := h_arg_4060 h_exists_155 h_loc_19046 h_loc_10133 h_loc_10724 h_loc_4534 h_loc_1522
  have h_loc_22617 : local_function_bound_1 := h_arg_9507 h_exists_155 h_loc_16441 h_loc_23754 h_loc_10724 h_loc_4534
  have h_loc_6388 : padic_subfield_valuation_condition := h_arg_4548 formHeight_1 h_loc_3291 h_loc_22617 h_loc_8475
  have h_loc_24760 : valuation_comparison_law := h_arg_12390 formHeight_1 h_loc_6388
  have h_loc_9579 : valued_field_transfer_condition_1 := h_arg_10610 h_exists_155 h_loc_845 h_loc_10133 h_loc_10724 h_loc_1522 h_loc_24760 h_loc_8475
  have h_loc_4591 : valuation_normalization_law := h_arg_12590 h_exists_155 h_loc_10133
  have h_loc_1863 : valuation_extension_hypothesis_1 := h_arg_12388 h_loc_23525
  have h_loc_955 : polynomial_valuation_condition := h_arg_8876
  have hTop : Top := h_arg_328 h_exists_155 h_loc_19046 h_loc_1863 h_loc_955 h_loc_22617 h_loc_4360
  have h_le_8207 : Lift := h_arg_12909 formHeight_1 h_loc_17720 h_loc_667 hSub
  have h_loc_14252 : valuation_compatibility_law := h_arg_9402 h_exists_155 h_loc_16887 h_le_8207
  have h_loc_14850 : affine_chart_data := h_arg_3264 h_exists_155 h_loc_22943 h_loc_17720 h_loc_14252 h_loc_4591 h_loc_1863 hTop h_loc_24760
  have dual_matrix_condition : operator_matrix_transport_and_adjoint := h_arg_5300 h_exists_155 h_loc_17720 h_loc_10133 h_loc_10724 h_loc_14252 h_loc_4591 h_loc_1863 hTop h_loc_22617 h_loc_9579
  have h_loc_16811 : monomial_parameter_condition := h_arg_14133 h_loc_11122 h_loc_19180 dual_matrix_condition
  have contains_special_linear_2 : ContainsSpecialLinear_1 := h_arg_4677 h_loc_1864 h_loc_14850
  have h_loc_19659 : ConePolynomialSystem := h_arg_6104 formHeight_1 contains_special_linear_2
  have h_loc_6426 : polynomial_base_change_condition := h_arg_11422 hSub
  have h_loc_16745 : continuous_derivative_condition_4 := h_arg_1382 h_loc_1864 h_loc_6426 h_loc_11122 h_loc_16811
  have h_loc_22338 : subspace_divisor_data_of_spanning := h_arg_9072 h_loc_4211 h_loc_16745
  have h_loc_4133 : absolute_value_valuation_compatibility := h_arg_2758 h_loc_6426
  have h_loc_19308 : parameter_and_sum_identities_of_ordered_chain := h_arg_13761
  have h_loc_10633 : complex_period_condition := h_arg_7233
  have h_loc_12774 : coefficient_field_condition := h_arg_2694 h_exists_155 h_loc_10133 h_loc_667
  have h_loc_2866 : DifferentialCoordinateSystem := h_arg_7166 h_exists_155 h_loc_19046 h_loc_4211 h_loc_12774
  have h_loc_5159 : projective_point_field_condition := h_arg_4348 h_exists_155 h_loc_19046 h_loc_2866
  have h_loc_10552 : basis_interpolation_valuation_condition := h_arg_10865 formHeight_1 h_loc_19180 h_loc_14850
  have h_loc_10748 : finrank_mul_ch_le_self_pairing := h_arg_9860 formHeight_1 h_loc_1864 h_loc_4211 h_loc_10633 h_loc_19308 h_loc_5159 h_loc_1646 h_loc_10552
  have h_loc_10044 : Count_1 := h_arg_11673
  have h_loc_11781 : signed_midpoint_valuation_interpolation := h_arg_10863 h_loc_10044 h_loc_14850
  have h_loc_8467 : rank_two_effective_line_sum := h_arg_2778 h_loc_1864 h_loc_4211 h_loc_10633 h_loc_19308 h_loc_5159 h_loc_2987 h_loc_11781
  have h_loc_19684 : line_pairing_nonpos_of_effective_difference := h_arg_11029 h_loc_4211 contains_special_linear_2
  have h_loc_10864 : subspace_pairing_le_top := h_arg_14094 h_loc_4211
  have h_loc_12495 : polynomial_descent_condition_4 := h_arg_2360
  have h_loc_997 : valuation_lifting_condition := h_arg_4165 h_loc_1864 h_loc_4211 h_loc_12495
  have h_loc_20634 : valuation_restriction_condition_13 := h_arg_5965 h_arg_6280 formHeight_1 h_loc_19659 h_loc_1864 h_loc_4211 h_loc_12495 h_loc_22338 h_loc_4133 h_loc_19308 h_loc_5159 h_loc_10748 h_loc_8467 h_loc_19684 h_loc_10864
  exact ⟨h_loc_997, h_loc_20634⟩

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
