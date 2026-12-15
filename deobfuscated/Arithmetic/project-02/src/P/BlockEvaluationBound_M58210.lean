import P.Full_M70473

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2

set_option linter.unusedVariables false

theorem block_evaluation_bound (h_arg_2668 : valued_extension_condition_39) (h_arg_10540 : weighted_submodule_condition) (h_arg_8511 : valuation_extension_condition_46) (h_arg_14524 : valuation_restriction_condition_26)
    (h_loc_2838 : valuation_ramification_condition_1) (h_arg_13849 : valuation_residue_condition) (h_arg_1528 : local_scalar_congruence_of_growth_duality) (h_loc_22189 : cone_tangent_specialization_condition) (h_arg_11331 : valuation_adjoin_condition)
    (h_arg_2934 : valuation_completion_condition) (h_le_8207 : lift_of_valuation_and_nonresonance) (h_arg_12620 : valuation_comparison_condition_42) (h_arg_6820 : integral_matrix_condition_2) (h_arg_7179 : valuation_independence_of_coordinate_frame)
    (h_loc_2468 : valuation_field_extension_condition_1) (h_loc_18598 : relation_witt_subring) (h_loc_13086 : independence_of_projective_valuation_bounds) (h_loc_15387 : valued_subfield_condition_2) (h_arg_2273 : finite_span_bound_3) (h_arg_9884 : valuation_tower_condition_13)
    (h_le_2504 : valued_extension_condition_10) (h_loc_10567 : polynomial_valuation_condition_31) (h_arg_12127 : valuation_embedding_condition_1) (h_arg_919 : valuation_restriction_principle_1) (h_arg_1671 : valuation_extension_condition_72)
    (h_arg_10637 : valued_extension_condition_18) (h_arg_7006 : valuation_specialization_condition_8) (h_loc_2915 : matrix_row_condition_of_dedekind) (h_le_5208 : standard_monomial_index_condition) (h_arg_4410 : intermediate_field_restriction_condition)
    (h_arg_5126 : number_field_extension_condition_123) (h_arg_8787 : subspace_degree_of_pairing_cone) (h_arg_12256 : valuation_integrality_condition_10) (h_le_4834 : full_of_binary_value_condition) (h_arg_7869 : field_parameter_condition_1)
    (h_arg_5123 : residue_field_bound) (h_arg_12465 : valuation_extension_principle_1) (h_arg_14621 : valuation_uniformity_condition_1) (h_loc_19796 : valuation_extension_property_16) (h_arg_12820 : valuation_compatibility_condition_15) (h_arg_3465 : valued_intermediate_field_condition_3)
    (h_arg_13576 : valued_intermediate_field_of_residue_comparison) (h_arg_3415 : meromorphic_continuity_of_radial_contraction) (h_loc_198 : valuation_normalization_condition_7) (h_le_3523 : valued_subfield_hypothesis_1) (h_loc_6388 : valuation_condition_of_normal_level_subgroup) (h_arg_5255 : valuation_field_assumption)
    (h_loc_122 : ultrascale_ball_condition) (h_loc_6143 : valuation_comparison_principle) :
    ValuationNormMeanHypotheses → Bou_101 → TranscendentalPlaceData.bounded_valuation_restriction_condition → Dual := fun h_arg_8385 h_arg_14317 h_arg_6055 =>
  have h_loc_17314 : pair_family_condition := h_arg_2668
  have h_loc_10772 : weighted_submodule_criterion := h_arg_10540
  have h_loc_18557 : EventualResidueModel := h_arg_14524
  have h_loc_4501 : BoundedArithmeticTheta := h_loc_2838
  have h_loc_9340 : local_field_extension_condition_1 := h_arg_13849 h_arg_8385
  have h_loc_720 : Lift := h_le_8207
  have h_loc_12357 : WittPolynomialWitness_1 := h_arg_12620
  have h_loc_12026 : is_valuation_independent := h_arg_7179
  have h_loc_19080 : dedekind_ideal_inequality_condition := h_arg_2273
  have h_loc_6649 : intermediate_field_place_condition_2 := h_arg_9884
  have h_loc_9965 : weighted_log_sum_degree_identity := h_arg_1671 h_arg_8385 h_arg_14317
  have h_loc_1370 : relfinrank_eq_fixing_subgroup_relindex := h_arg_10637
  have h_loc_13178 : place_degree_bound_1 := h_arg_7006
  have h_loc_18831 : matrix_row_condition := h_loc_2915
  have h_loc_15273 : weighted_sum_condition := h_arg_12256
  have h_loc_3689 : residue_lifting_property := h_arg_12465
  have h_loc_18515 : arbitrarily_large_binomial_inequality := h_arg_14621
  have h_loc_17379 : valuation_restriction_condition := h_loc_19796
  have h_loc_14105 : residue_comparison_condition := h_arg_3465
  have h_loc_1752 : meromorphic_continuity_condition_3 := h_arg_3415
  have h_loc_8375 : local_field_comparison_condition := h_arg_8511 h_arg_6055 h_loc_10772
  have h_loc_9179 : local_scalar_congruence := h_arg_1528 h_loc_10772
  have h_loc_15312 : Sub_100 := h_arg_6820 h_loc_12357
  have h_loc_3100 : CompatibleScaleExtensions := h_loc_2468 h_loc_720
  have h_loc_1960 : valuation_extension_hypothesis := h_loc_15387 h_loc_720
  have h_loc_18167 : wit_100 := h_le_2504 h_loc_4501 h_loc_19080 h_loc_6649
  have h_loc_498 : projective_valuation_matrix_condition := h_loc_10567 h_arg_6055 h_loc_17314
  have h_loc_7650 : place_normalization_property := h_arg_12127 h_loc_12357
  have h_loc_14706 : sta_100 := h_le_5208 h_loc_1370 h_loc_13178 h_loc_18831
  have h_loc_19429 : Full_1 := h_le_4834 h_loc_17314
  have h_loc_19352 : WeightedLevelRepresentation := h_arg_7869 h_loc_17314
  have h_loc_215 : has_hilbert_growth := h_arg_12820 h_loc_18557 h_loc_3689 h_loc_18515 h_loc_17379
  have h_loc_15678 : pair_of_inter_by_repetition := h_arg_13576 h_loc_14105
  have h_loc_4334 : OrthogonalCoordinateConditions := h_loc_198 h_loc_1752
  have h_loc_19436 : SiegelGeneratorStep := h_loc_22189 h_loc_9179
  have h_loc_13871 : place_compatibility_condition_1 := h_arg_2934 h_loc_8375
  have h_loc_19990 : IndependentTriple := h_loc_18598 h_loc_12357 h_loc_12026 h_loc_3100
  have h_loc_10969 : field_tower_coordinate_size_identity := h_arg_919 h_loc_498 h_loc_7650
  have h_loc_23974 : characteristic_radius_condition := h_arg_4410 h_loc_9965 h_loc_14706
  have h_loc_21989 : residue_polynomial_condition := h_arg_5123 h_loc_17314 h_loc_8375 h_loc_18557 h_loc_15273 h_loc_19429 h_loc_19352
  have h_loc_4079 : LocalGeneratingSystemBounds := h_le_3523 h_loc_4334
  have h_loc_16759 : place_uniformity_bound := h_arg_11331 h_loc_19436
  have h_loc_12977 : Indep := h_loc_13086 h_loc_15312 h_loc_12026 h_loc_19990
  have h_loc_13996 : padic_subfield_valuation_condition := h_loc_6388 h_loc_4079
  have h_loc_23640 : FiberDegreeBounds := h_arg_5126 h_loc_12977 h_loc_10969 h_loc_23974
  have h_loc_1816 : SubspaceDegree := h_arg_8787 h_loc_16759 h_loc_13871 h_loc_720 h_loc_12977 h_loc_1960 h_loc_18167 h_loc_23640
  have h_loc_14554 : valuation_extension_property_5 := h_arg_5255 h_loc_18557 h_loc_4501 h_loc_9340 h_loc_1816 h_loc_21989 h_loc_215 h_loc_15678
  have h_loc_8066 : sub_100 := h_loc_122 h_loc_17314 h_loc_18557 h_loc_4501 h_loc_9340 h_loc_15312 h_loc_13996 h_loc_14554
  have h_loc_17613 : Dual := h_loc_6143 h_loc_17314 h_loc_8066
  h_loc_17613

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
