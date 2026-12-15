import P.GradedOperatorExpansion_M36065

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

theorem block_evaluation_bound (h1 : dedekind_height_of_bounded_interpolation) (h2 : split_place_condition) (h3 : binary_rational_region_reduction) (h4 : ring_structure_condition) (h5 : polynomial_field_hypothesis) (abv_100 : archimedean_place_condition_1)
    (h7 : inert_place_condition) (h_loc_9582 : local_place_condition_2) (h_loc_102 : isolated_place_condition) (hlo_156 : marked_place_condition) (h_loc_5274 : exceptional_place_condition) (h12 : generic_place_condition)
    (h13 : global_place_condition_3) (h_le_3817 : valuation_restriction_condition_84) (h_lt_190 : place_extension_condition_1) (h_lt_382 : base_place_condition) (h_loc_7572 : intermediate_field_valuation_condition_48) (h_le_5742 : divisor_valuation_condition)
    (h_loc_4145 : extended_place_condition) (h_le_6587 : restricted_place_condition) (h21 : compatible_place_condition) (h_loc_5346 : place_extension_condition_11) (h23 : place_compatibility_condition) (h_loc_19667 : modular_independence_hypothesis)
    (h_loc_10886 : principal_place_condition) (h_loc_12469 : effective_place_condition) (h_loc_8971 : place_restriction_condition) (h_loc_20446 : intermediate_field_integrality_27) (h_loc_21370 : residual_place_condition) (h_le_6153 : monodromy_valuation_condition)
    (h31 : lang_silverman_bound_of_witt_and_ideal_data) (h32 : relative_place_condition) (h_loc_14523 : valued_subfield_condition_4) (neg_three_quarters_lt_im : local_place_condition) (h_le_2910 : induced_place_condition) (h_loc_21707 : normalized_place_condition_2)
    (h_loc_3245 : bounded_place_condition) (G : Ground_1) (K : CoordinateFrameHypotheses) (W : DifferentialExactnessHypotheses) :
    GaussSumFactorizationData ∧ binary_polynomial_rational_region ∧ (presentation_parameter_condition → simultaneous_model_existence_condition → exists_integral_projective_local_section) :=
  have matrix_transform_bound_mono_1 := h1 G K W
  have ac := h5 G K (h2 G K) (h4 G K matrix_transform_bound_mono_1 (h3 G K W))
  have m768693 := h7 G K matrix_transform_bound_mono_1
  have ins := h_lt_382 (h_loc_9582 G K (abv_100 G.has_100) m768693) h12 neg_three_quarters_lt_im (h13 G K m768693 (h_loc_5274 G K (hlo_156 G K))) (h_le_3817 G K (h_loc_102 G K m768693))
    (h_lt_190 G K)
  have re := h_loc_7572 K.skel
  have st := h_le_5742 G K
  have ta := h_loc_4145 G K W
  have bounded_complexity_of_uniform_implication := h_loc_19667 G K (h_loc_5346 G K ta (h21 G K W st (h_le_6587 G K ta))) (h23 K.skel) (h_loc_21707 G K st (h_le_2910 G K))
  have ha := h_loc_10886 G K
  have auxiliary_polynomial_substitution_1 := h_loc_12469 G K ac m768693 ha
  have wed_100 := h_loc_8971 ins ha auxiliary_polynomial_substitution_1
  ⟨⟨K.skel, K.gaussSum, K.vertex, K.coord, K.factor, K.split, K.inside, K.middle, K.finite_valuation_condition_2, K.degree, K.fill,
    K.move, ac, K.finite_valuation_condition_8, W.exists_theta_mem_mul_with_smul_identity, W.chains⟩, h_loc_14523 G K W (h32 G K m768693 ins re bounded_complexity_of_uniform_implication),
    fun c n => h31 K n re wed_100 (h_loc_21370 K c bounded_complexity_of_uniform_implication auxiliary_polynomial_substitution_1) (h_le_6153 K c re bounded_complexity_of_uniform_implication auxiliary_polynomial_substitution_1 wed_100 (h_loc_20446 K.skel) (h_loc_3245 K.skel))⟩

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
