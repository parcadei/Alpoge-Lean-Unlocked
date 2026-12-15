import P.CutOutInWeight_M09808

namespace w_arith.IntermediateFieldIndependence_2.Pair

theorem block_evaluation_bound (h1 : birational_of_bounded_height_interpolation) (h2 : dedekind_height_of_bounded_interpolation) (h3 : cone_tangent_specialization_condition) (h4 : valued_field_density_condition) (h5 : valuation_field_extension_property) (abv_100 : valued_field_comparison_condition)
    (h7 : tower_constants_of_height_interpolation) (h_loc_9582 : valuation_base_change_of_differential_model) (h_loc_102 : valued_field_normalization_condition) (hlo_156 : valuative_reduction_condition) (g : weight_cutout_valuation_extension_condition) (h12 : valued_intermediate_field_of_norm_mean) (h13 : cut_out_in_weight_of_norm_mean)
    (h_le_3817 : filtered_matrix_expansion_of_valuation_norm_mean_1) (h_lt_190 : valued_field_embedding_condition_2) (h_lt_382 : valued_field_compatibility_condition) (h_loc_7572 : valued_field_lifting_condition) (h_le_5742 : valuation_comparison_principle) (h_loc_4145 : valued_field_descent_condition)
    (h_le_6587 : valuation_extension_condition_5) (c : Bou_101) (a : ValuationNormMeanHypotheses) (b : differential_exactness_valuation_condition) (p : binary_polynomial_value_condition) (s : Positivity_1) (n : Count_1) : Core :=
  have pl := h_lt_190 a g (h_le_3817 a)
  have function_subring_on := h_lt_382 a (h12 c a) (h13 a) (h_le_3817 a) pl
  h_le_6587 c a b s n (h_loc_102 c (h3 c (h2 c (h1 c))) (h4 c) (h_loc_9582 c (h5 c) (abv_100 c) (h7 c))) (hlo_156 c) (h12 c a) (h13 a) (h_le_3817 a) function_subring_on
    (h_loc_7572 a g (h12 c a) (h13 a) (h_le_3817 a) pl function_subring_on) (h_le_5742 c p) (h_loc_4145 c a b g (h13 a) (h_le_3817 a) pl function_subring_on)

end w_arith.IntermediateFieldIndependence_2.Pair
