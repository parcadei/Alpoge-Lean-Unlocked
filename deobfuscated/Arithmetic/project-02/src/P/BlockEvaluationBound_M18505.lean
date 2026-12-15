import P.TranslatedThresholdFamily_M97857

namespace w_arith.ValuedFieldExtensions_5.Data_1

open IntermediateFieldIndependence_2

theorem block_evaluation_bound (h1 : number_field_absolute_value_condition_95) (h2 : polynomial_relation_principle) (h3 : archimedean_bound_condition_6) (h4 : nonarchimedean_bound_condition_3) (h5 : hypersurface_chart_condition) (abv_100 : local_height_condition_17)
    (h7 : arithmetic_elimination_condition_1) (h_loc_9582 : local_height_hypothesis) (h_loc_102 : absolute_value_bound_of_uniform_height_bound) (hlo_156 : global_height_condition_4) (h_loc_5274 : absolute_value_extension_condition_23) (h12 : tangent_of_valuation_chain)
    (h13 : absolute_value_comparison_condition_7) (h_le_3817 : valuation_extension_comparison_1) (h_lt_190 : place_bound_condition) (h_lt_382 : height_product_condition_1) (h_loc_7572 : ultrascale_ball_condition) (h_le_5742 : height_sum_condition_1) (h_loc_4145 : valued_extension_of_normal_level_subgroup)
    (h_le_6587 : height_growth_condition_8) (h21 : uniform_height_condition_1) (h_loc_5346 : finite_log_condition_2) (h23 : global_absolute_value_criterion) (h_loc_19667 : arithmetic_growth_of_local_bounds) (h_loc_10886 : valued_intermediate_field_of_norm_mean) (h_loc_12469 : effective_height_condition_2)
    (h_loc_8971 : dedekind_height_of_bounded_interpolation) (h_loc_20446 : height_comparison_condition_2) (h_loc_21370 : field_degree_condition_of_degree_two) (h_le_6153 : valuation_condition_of_normal_level_subgroup) (h31 : valuation_height_condition) (h32 : intermediate_field_integrality_condition_1)
    (h_loc_14523 : padic_proximity_of_siegel_hypotheses) (neg_three_quarters_lt_im : residue_set_of_interpolation_and_comparison) (h_le_2910 : valuation_field_assumption) (h_loc_21707 : modular_rank_bound_1) (h_loc_3245 : disjoint_blocks_core_extension_condition) (h_le_8507 : reconstruction_hypothesis)
    (h_loc_18377 : absolute_value_bound_24) :
    NormalLevelSubgroup → finite_support_field_condition → Val.EquivariantRadialContraction → valued_extension_condition.AbsoluteValueExtensionLaws → RingExpr.EquivariantRadialContraction → IntegralZeroSetBounds.EquivariantRadialContraction → Local_1 → PointSubgroupData → is_arithmetic_subgroup ∧ approximation_bound_of_polynomial_direction := fun k n v p t s l f =>
  have h_loc_22418 : polynomial_fiber_hypothesis := h1 v.poly
  have h_loc_14848 : Regular_1 := h2 k.has_100 v.relation_of_nonmembership
  have h_loc_19849 : absolute_value_coordinate_condition := h3 k.has_100 v h_loc_14848
  have h_loc_25043 : polynomial_variable_bound_1 := h4 k.has_100 v v.absolute_value_compatibility_18 h_loc_22418 h_loc_14848
  have points' : FieldPointFunctor := h5 k.has_100 v.valuation_compatibility_16 h_loc_14848 h_loc_19849 h_loc_25043
  have h_loc_12402 : FinsetEnumeration := abv_100 k.has_100 v.relation_of_nonmembership
  have h_loc_4020 : RelatedMatrixImages := h7 t.exists_complementary_rank_minor points'
  have h_loc_11606 : local_height_condition := h_loc_9582 k.has_100 t h_loc_14848 points'
  have h_loc_13631 : prime_power_window_absolute_value_bound := h_loc_102 l.1 t points' h_loc_11606
  have h_loc_11819 : absolute_value_comparison_2 := hlo_156 t
  have h_loc_14643 : adjoint_span_and_even_four_point_bounds := h_loc_5274 t h_loc_11819
  have sequence_conditions : Tangent_1 := h12 t.exists_complementary_rank_minor
  have h_loc_23499 : local_height_bound_1 := h13 k.has_100
  have volume' : valued_extension_condition_1 := h_le_3817 k.valuation_group_data l.2.1 t points'
  have h_loc_14582 : TranslatedThresholdFamily := h_lt_190 k n l.1 l.2.2.1 f h_loc_13631 sequence_conditions h_loc_23499 volume'
  have h_loc_13882 : local_absolute_value_bound_2 := h_lt_382 s
  have inner' : sub_100 := h_loc_7572 t s h_loc_14643 sequence_conditions h_loc_14582 h_loc_13882
  have h_loc_17795 : translated_threshold_height_condition := h_le_5742 v.valuation_compatibility_16 p
  have h_loc_7269 : siegel_family_valued_extension_condition := h_loc_4145 p h_loc_17795
  have h_loc_18972 : measure_regular_on := h_le_6587 p h_loc_17795
  have h_loc_17577 : weighted_coordinate_height_formula := h21 k.has_100 v.relation_of_nonmembership t.exists_complementary_rank_minor
  have level' : IterateUpperBound := h_loc_5346 t s h_loc_12402 h_loc_14643 h_loc_17577
  have h_loc_22991 : cone_system_linear_height_bound := h23 p t.exists_complementary_rank_minor points' h_loc_12402 h_loc_17795 h_loc_18972 h_loc_17577 level'
  have upper' : arithmetic_growth_condition := h_loc_19667 t.exists_complementary_rank_minor points' h_loc_4020 h_loc_13631 h_loc_17795 h_loc_17577
  have h_loc_10821 : valued_intermediate_field_condition := h_loc_10886 k.has_100 k.place_algebra_condition
  have h_loc_10089 : global_height_bound_1 := h_loc_12469 k.has_100 v.relation_of_nonmembership h_loc_14848
  have dedekind_condition_9 : dedekind_height_condition_12 := h_loc_8971 k.has_100 v v.absolute_value_compatibility_18 h_loc_14848
  have h_loc_24070 : weighted_sum_condition_1 := h_loc_20446 t.exists_complementary_rank_minor h_loc_10089 dedekind_condition_9
  have first' : submodule_group_condition_8 := h_loc_21370 s h_loc_10821 h_loc_24070
  have down' : padic_subfield_valuation_condition := h_le_6153 s
  have up' : bounded_lattice_pairs_of_mem := h31 k.has_100 s h_loc_24070
  have adapted_family_of_theta_relations : is_adapted_family := h32 s h_loc_24070 down'
  have close' : PadicPointProximity := h_loc_14523 t s points' h_loc_12402 h_loc_14643 down'
  have start' : zmod_finset_condition := neg_three_quarters_lt_im p t s first' down' adapted_family_of_theta_relations close'
  have h_loc_24888 : valuation_extension_property_5 := h_le_2910 s h_loc_12402 h_loc_4020
  have h_loc_12042 : FinitePrefixPermutation := h_loc_21707 l.1 s points' h_loc_12402 h_loc_4020
  have h_loc_9430 : prime_decomposition_condition := h_loc_3245 p s sequence_conditions h_loc_13882 inner' h_loc_7269 upper' up' h_loc_24888 h_loc_12042
  have second' : valuation_matches_extension := h_le_8507 l.2.2.2 level' start' h_loc_9430
  have h_loc_6831 : is_arithmetic_subgroup := h_loc_18377 p h_loc_22991 second'
  ⟨h_loc_6831, second'⟩

end w_arith.ValuedFieldExtensions_5.Data_1
