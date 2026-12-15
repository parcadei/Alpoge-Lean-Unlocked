import P.RationalUltrascale_M62789

namespace w_arith.ValuedFieldExtensions_5.Loc

open IntermediateFieldIndependence_2

theorem block_evaluation_bound (h1 : entry_valuation_bound) (h2 : tower_condition_of_valued_matrix) (h3 : determinant_valuation_condition) (h4 : matrix_valuation_compatibility) (h5 : matrix_product_valuation_condition) (abv_100 : valuation_interpolation_condition)
    (h7 : valuation_matrix_condition_7) (h_loc_9582 : valuation_extension_of_discriminant_error) (h_loc_102 : place_averaging_of_discriminant_error) (hlo_156 : local_scalar_congruence_of_growth_duality) (h_loc_5274 : residue_derivation_compat_of_growth_duality) (h12 : matrix_entry_bound_3)
    (h13 : matrix_valuation_condition) (h_le_3817 : minor_valuation_condition) (h_lt_190 : matrix_inverse_valuation_condition) (h_lt_382 : matrix_norm_condition_2) (h_loc_7572 : matrix_minor_bound) (h_le_5742 : theta_graded_operator_expansion_condition)
    (h_loc_4145 : matrix_integrality_hypothesis) (h_le_6587 : matrix_valuation_bound_3) (h21 : matrix_valuation_bound_7) (h_loc_5346 : bounded_embedding_set_of_rank_conditions) (h23 : matrix_determinant_bound)
    (h_loc_19667 : matrix_inverse_bound) (h_loc_10886 : matrix_row_bound) (h_loc_12469 : matrix_valuation_condition_10) (h_loc_8971 : matrix_valuation_condition_14) (h_loc_20446 : matrix_valuation_of_residue_coordinates) (h_loc_21370 : valuation_frame_condition_1)
    (h_le_6153 : elimination_of_lifted_substitution) (h31 : matrix_valuation_condition_12) (h32 : multivariate_polynomial_condition_11) (h_loc_14523 : matrix_column_bound) (neg_three_quarters_lt_im : valued_intermediate_field_of_norm_mean) (h_le_2910 : matrix_rank_condition)
    (h_loc_21707 : valuation_matrix_condition_3) (h_loc_3245 : has_valuation_rank_bound) (h_le_8507 : valuation_matrix_bound_4) (h_loc_18377 : matrix_valuation_bound_5) (hlo_139 : ultrascale_valuation_submodule_condition)
    (h_loc_10309 : local_height_hypothesis) (h42 : matrix_integrality_condition) (h_loc_24111 : matrix_valuation_condition_13) :
    GrowthDualityHypotheses → Local_1 := fun T =>
  have h_loc_24695 : valued_matrix_condition := h1
  have det_eq_schur_complement_of_one : number_field_tower_condition := h2 T.val.pole h_loc_24695
  have h_loc_6390 : matrix_valuation_bound_1 := h3 T.exists_map_of_projective_relations.valuation_group_data
  have h_loc_381 : valued_matrix_condition_1 := h4
  have h_loc_2317 : valued_matrix_criterion := h5 T.exists_map_of_projective_relations.valuation_group_data h_loc_6390 h_loc_381
  have avoid : root_relation_place_condition := abv_100
  have absolute_value_independence_holds : graded_expansion_absolute_value_independence := h7 T
  have ideal : valuation_extension_condition := h_loc_9582 T
  have mean : PlaceAveragingData := h_loc_102 T ideal
  have exists_polynomial_quotients_and_remainder : local_scalar_congruence := hlo_156 T ideal
  have aev_100 : residue_derivation_compatible := h_loc_5274 T ideal
  have h_loc_13639 : valued_matrix_hypothesis := h12 T
  have h_loc_8095 : matrix_reduction_condition := h13 T absolute_value_independence_holds ideal aev_100 h_loc_13639
  have h_loc_19896 : matrix_lift_condition_1 := h_le_3817 T
  have h_loc_5475 : valued_matrix_integrality_condition := h_lt_190 T
  have h_loc_14566 : valued_matrix_property := h_lt_382 T h_loc_19896 h_loc_5475
  have extend_derivation_family_1 : CompatibleResidueCoordinates := h_loc_7572 T h_loc_19896 h_loc_5475 h_loc_14566
  have exact : BlockNormalForm := h_le_5742 T absolute_value_independence_holds ideal mean extend_derivation_family_1
  have h_loc_3880 : valued_matrix_law := h_loc_4145 T
  have h_loc_10919 : tagged_map_preserves_marked_fibers_and_degree := h_le_6587 T.loc.skel
  have h_loc_1253 : matrix_valuation_criterion := h21 T h_loc_10919
  have short : bounded_embedding_set := h_loc_5346 T h_loc_3880 h_loc_1253
  have h_loc_12082 : matrix_valuation_hypothesis := h23 T ideal mean
  have h_loc_188 : section_nonvanishing_under_specialization := h_loc_19667 T
  have h_loc_20127 : matrix_valuation_comparison := h_loc_10886 T absolute_value_independence_holds h_loc_12082 h_loc_188
  have h_loc_14063 : matrix_valuation_law := h_loc_12469 T absolute_value_independence_holds ideal
  have logarithmic_weight : rational_approximation_region := h_loc_8971 T absolute_value_independence_holds ideal exists_polynomial_quotients_and_remainder h_loc_14063
  have combine : exists_section_with_local_order_bounds := h_loc_20446 T avoid absolute_value_independence_holds ideal h_loc_8095 extend_derivation_family_1
  have pick : local_coordinates_polynomial_valuation_bound := h_loc_21370 T absolute_value_independence_holds h_loc_8095 combine
  have solve : polynomial_elimination_principle := h_le_6153 T absolute_value_independence_holds ideal logarithmic_weight
  have finset_operator_sum : scaled_section_pair_decomposition := h31 T absolute_value_independence_holds ideal
  have span : Span := h32 T absolute_value_independence_holds ideal pick solve finset_operator_sum
  have h_loc_4473 : graded_product_approximation := h_loc_14523 T absolute_value_independence_holds ideal mean exact
  have choose : valued_intermediate_field_condition := neg_three_quarters_lt_im T absolute_value_independence_holds ideal mean extend_derivation_family_1 h_loc_20127
  have power_family_bound : uniform_pair_approximation := h_le_2910 T absolute_value_independence_holds short span h_loc_4473 choose
  have residue_point_subspace : matrix_valuation_axiom := h_loc_21707 T h_loc_6390 absolute_value_independence_holds mean
  have length : local_section_coefficient_sum_bound := h_loc_3245 T h_loc_24695 absolute_value_independence_holds mean
  have h_loc_6998 : trace_bound_valuation_extension_condition := h_le_8507 T
  have h_loc_11662 : valued_matrix_bound := h_loc_18377 T det_eq_schur_complement_of_one h_loc_2317 residue_point_subspace h_loc_6998
  have scale : RationalUltrascale := hlo_139 T h_loc_6998
  have colon : local_height_condition := h_loc_10309
  have h_loc_16813 : valuation_extension_condition_90 := h42 T extend_derivation_family_1 h_loc_6998 h_loc_11662
  have h_loc_14891 : uniform_linear_form_valuation_bound_by_genus := h_loc_24111 T absolute_value_independence_holds power_family_bound length h_loc_11662 scale colon
  ⟨T.val.field_algebra_condition_14, h_loc_6998, h_loc_16813, h_loc_14891⟩

end w_arith.ValuedFieldExtensions_5.Loc
