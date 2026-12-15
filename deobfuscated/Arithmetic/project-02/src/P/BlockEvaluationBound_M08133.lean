import P.InvariantSiegelFamily_M10740

namespace w_arith.ValuedFieldExtensions_5.Inter

theorem block_evaluation_bound
    (analytic_field_property_1 : evaluation_derivative_linear_combination) (valuation_specialization_of_discriminant_error : valuation_specialization_of_siegel_family) (subfield_valuation_bound : intermediate_valuation_approximation) (matrix_valuation_estimate_3 : intermediate_valuation_density) (valuation_field_identity : derivation_iterate_bound_of_ideal_conditions)
    (matrix_extension_bound : intermediate_valuation_separation) (intermediate_valuation_comparison_holds : two_operator_vanishing_of_tensor_density) (field_matrix_comparison : intermediate_valuation_extension_1) (valuation_extension_bound_holds_2 : quantitative_condition_of_siegel_family) (valuation_frame_condition_holds : valuation_frame_condition_1)
    (projective_ideal_property : polynomial_valuation_condition_31) (matrix_field_bound : intermediate_valuation_restriction_1) (matrix_valuation_extension_1 : independence_of_projective_valuation_bounds) (weighted_height_bound_of_derivation_iterates : valuation_base_change_criterion) (matrix_subfield_estimate : valuation_extension_comparison_1)
    (integer_valuation_bound : intermediate_valuation_normalization) (intermediate_field_condition_holds_9 : intermediate_field_condition_12) (adjoin_valuation_transfer : valued_extension_of_normal_level_subgroup) (matrix_field_estimate : intermediate_valuation_interpolation) (intermediate_valuation_boundedness_holds : intermediate_valuation_boundedness)
    (matrix_extension_estimate : intermediate_valuation_descent_1) (matrix_restriction_bound : intermediate_valuation_lifting) (subfield_matrix_bound_1 : valuation_field_condition_of_siegel_bounds) (valuation_matrix_comparison_3 : padic_proximity_of_siegel_hypotheses) :
    NormalLevelSubgroup → DiscriminantErrorHypotheses → effective_form_valuation_extension_condition := by
  intro k l
  have map_product_le_add_degree_1 : Inv_100 := analytic_field_property_1 k
  have h_loc_9109 : local_section_factor_and_value_formulas := valuation_specialization_of_discriminant_error k l map_product_le_add_degree_1
  have h_loc_671 : level_valuation_norm_and_section_factorization := subfield_valuation_bound k l h_loc_9109
  have h_loc_13994 : valuation_at_level_mul_law := matrix_valuation_estimate_3 k l map_product_le_add_degree_1 h_loc_9109 h_loc_671
  have dual_polynomial_condition : derivation_iterate_bound := valuation_field_identity k l h_loc_9109 h_loc_671 h_loc_13994
  have h_loc_12997 : TensorDensityOperator := matrix_extension_bound k
  have h_loc_6727 : two_operator_vanishing_principle := intermediate_valuation_comparison_holds k l h_loc_12997
  have h_loc_1664 : subfield_valuation_bound_2 := field_matrix_comparison k l map_product_le_add_degree_1 h_loc_9109 h_loc_671 h_loc_6727
  have h_le_5972 : Quantitative_1 := valuation_extension_bound_holds_2 k map_product_le_add_degree_1 dual_polynomial_condition h_loc_1664
  have h_loc_23824 : local_coordinates_polynomial_valuation_bound := valuation_frame_condition_holds
  have h_loc_10567 : projective_valuation_matrix_condition := projective_ideal_property k l map_product_le_add_degree_1 h_loc_9109
  have h_loc_6057 : Med_100 := matrix_field_bound k map_product_le_add_degree_1 h_loc_23824 h_loc_10567
  have h_loc_13086 : Indep := matrix_valuation_extension_1 k map_product_le_add_degree_1 h_loc_13994 dual_polynomial_condition h_le_5972 h_loc_23824 h_loc_10567
  have h_loc_848 : weighted_subspace_height_le_affine_sum_add := weighted_height_bound_of_derivation_iterates k map_product_le_add_degree_1 h_loc_13994 dual_polynomial_condition
  have h_loc_3251 : valued_extension_condition_1 := matrix_subfield_estimate k map_product_le_add_degree_1 h_loc_13994 dual_polynomial_condition h_loc_10567 h_loc_6057 h_loc_13086 h_loc_848
  have h_loc_10375 : valuation_subring_extension_along_embedding := integer_valuation_bound
  have h_loc_12412 : bombieri_lang_height_hypothesis := intermediate_field_condition_holds_9 k map_product_le_add_degree_1 h_loc_10375
  have h_loc_845 : siegel_family_valued_extension_condition := adjoin_valuation_transfer k
  have h_loc_14948 : valued_extension_condition := matrix_field_estimate map_product_le_add_degree_1 h_loc_23824 h_loc_10567 h_loc_13086 h_loc_12412 h_loc_845
  have h_loc_7257 : exists_integral_multiple_and_local_quotient := intermediate_valuation_boundedness_holds
  have h_loc_20783 : valuation_extension_condition_15 := matrix_extension_estimate h_loc_23824 h_loc_10567 h_loc_13086 h_loc_845
  have h_loc_638 : valuation_restriction_condition_10 := matrix_restriction_bound k l map_product_le_add_degree_1 h_loc_23824 h_loc_10567
  have h_loc_22014 : effective_form_pairing_lower_bound := subfield_matrix_bound_1 k l map_product_le_add_degree_1 h_le_5972 h_loc_23824 h_loc_10567 h_loc_10375 h_loc_12412 h_loc_845 h_loc_7257 h_loc_20783 h_loc_638
  have h_loc_17484 : PadicPointProximity := valuation_matrix_comparison_3 k map_product_le_add_degree_1 dual_polynomial_condition h_loc_23824 h_loc_10567 h_loc_3251 h_loc_845 h_loc_20783 h_loc_638 h_loc_22014
  intro L Ω K _ _ _ _ _ t x ht hx
  choose r hr using h_loc_14948 L Ω K t x ht hx
  refine ⟨Finsupp.linearCombination ℚ fun T' => Finsupp.linearCombination ℚ (r T'), h_loc_17484 L Ω K t x ht hx _ ?_⟩
  intro T' T
  simpa using hr T' T

end w_arith.ValuedFieldExtensions_5.Inter
