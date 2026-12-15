import P.HomogeneousVanishingBound_M21158

namespace w_arith.ValuedFieldExtensions_5.Val

open IntermediateFieldIndependence_2

theorem block_evaluation_bound (h1 : vanishing_bound_abs_value_valuation_condition) (h2 : valuation_absolute_value_compatibility) (h3 : vanishing_bound_abs_value_condition) (h4 : vanishing_bound_valuation_condition) (h5 : absolute_value_valuation_property) (abv_100 : vanishing_bound_abs_value_compatibility)
    (h7 : vanishing_bound_valuation_compatibility) (h_loc_9582 : residue_ring_linear_independence_condition) (h_loc_102 : vanishing_bound_abs_value_bound) (hlo_156 : vanishing_bound_valuation_bound) (h_loc_5274 : vanishing_bound_abs_value_comparison)
    (h12 : inner_product_ring_action_of_polynomial_charts) (h13 : vanishing_bound_valuation_comparison) (h_le_3817 : vanishing_bound_abs_value_extension_condition) (h_lt_190 : finite_log_condition_1) (h_lt_382 : vanishing_bound_valuation_extension_condition)
    (h_loc_7572 : absolute_value_restriction_3) (h_le_5742 : vanishing_bound_abs_value_valuation_compatibility) (h_loc_4145 : vanishing_bound_valuation_abs_value_compatibility) (h_le_6587 : vanishing_bound_comparison_of_abs_values) (h21 : ideal_sheaf_locus_of_coefficient_condition)
    (h_loc_5346 : valuation_absolute_value_comparison) (h23 : dedekind_extension_condition) (h_loc_19667 : valuation_restriction) (h_loc_10886 : vanishing_bound_abs_value_normalization_condition) (h_loc_12469 : absolute_value_valuation_criterion_alias) (h_loc_8971 : vanishing_bound_valuation_normalization_condition)
    (h_loc_20446 : vanishing_bound_abs_value_estimate) (h_loc_21370 : valuation_estimate) (h_le_6153 : vanishing_bound_abs_value_hypothesis) (h31 : valuation_hypothesis_2) :
    Bou_101 → binary_polynomial_value_condition → TranscendentalPlaceData.bounded_valuation_restriction_condition → TranscendentalPlaceData.valuation_extension_compatibility_1 → EquivariantRadialContraction := fun c p e d =>
  have valuation_compatibility_16 : exists_valuation_of_abs_nat_le_one := h1
  have place_valuation_condition_3 : valuation_extension_compatibility_4 := h2
  have h_loc_12940 : absolute_value_compatibility_7 := h3 e place_valuation_condition_3
  have field_valuation_condition_19 : absolute_value_valuation_compatibility_7 := h4 e
  have exists_lift_of_jacobian_ne_zero : absolute_value_compatibility := h5
  have valuation_group_condition : absolute_value_valuation_compatibility_6 := abv_100 exists_lift_of_jacobian_ne_zero
  have elimination_polynomial : comap_polynomial_nat_degree_bound := h7 c
  have relation_of_nonmembership : ideal_growth_bound := h_loc_9582 c d
  have absolute_value_compatibility_18 : comap_polynomial_eval_place_sum := h_loc_102 c relation_of_nonmembership elimination_polynomial
  have extend_atlas_at_index : comap_power_degree_bound := hlo_156 c relation_of_nonmembership elimination_polynomial
  have abs_value_valuation_condition : place_sum_eq_residue_sum := h_loc_5274 c relation_of_nonmembership
  have traceForm : InnerProductRingAction := h12 c relation_of_nonmembership elimination_polynomial absolute_value_compatibility_18 abs_value_valuation_condition
  have h_loc_9288 : translated_derivation_eq_neg_residue_sum := h13 c relation_of_nonmembership
  have field_algebra_condition_14 : translated_coordinate_eq_neg_trace_term := h_le_3817 c p relation_of_nonmembership traceForm h_loc_9288
  have exists_homogeneous_substitution : finsupp_integer_weight_compatibility := h_lt_190 relation_of_nonmembership extend_atlas_at_index
  have valuation_condition_5 : exists_frobenius_lift_with_residue_bound := h_lt_382 place_valuation_condition_3 h_loc_12940 field_valuation_condition_19 relation_of_nonmembership extend_atlas_at_index
  have below : rooted_direction_relation := h_loc_7572 place_valuation_condition_3 valuation_group_condition relation_of_nonmembership extend_atlas_at_index
  have valuation_finset_condition_2 : aeval_div_prod_pow_mem_valuation_subring := h_le_5742 place_valuation_condition_3
  have valuation_condition_18 : exists_frame_pow_mul_mem_valuation_ring := h_loc_4145 place_valuation_condition_3 valuation_group_condition relation_of_nonmembership extend_atlas_at_index valuation_finset_condition_2
  have almost_everywhere_radius_membership : absolute_value_compatibility_1 := h_le_6587 place_valuation_condition_3
  have minimal_polynomial_condition : ideal_sheaf_locus_condition := h21 place_valuation_condition_3
  have commutator_has_prime_power_order : factorial_weighted_derivation_bound := h_loc_5346 almost_everywhere_radius_membership minimal_polynomial_condition
  have inertia_action_of_finite_order : SublatticeShiftAndTailConditions := h23 c e place_valuation_condition_3 relation_of_nonmembership commutator_has_prime_power_order
  have h_loc_5372 : ball_sum_valuation_mul_prod_le := h_loc_19667 place_valuation_condition_3
  have h_loc_22087 : absolute_value_valuation_bound := h_loc_10886 place_valuation_condition_3 relation_of_nonmembership abs_value_valuation_condition traceForm h_loc_5372
  have parent : exists_ultrametric_parent_decomposition := h_loc_12469
  have edge : WittPolynomialWitness := h_loc_8971 parent
  have valuation_index_condition_1 : local_valuation_property_1 := h_loc_20446 abs_value_valuation_condition traceForm exists_homogeneous_substitution h_loc_22087 parent
  have finite_valuation_condition_7 : trace_valuation_lt_one_of_transport_bounds := h_loc_21370 abs_value_valuation_condition traceForm h_loc_22087 edge
  have h_loc_1872 : absolute_value_valuation_hypothesis := h_le_6153
  have valued_field_condition_13 : coordinate_bound_le_first_of_transport_approx := h31 h_loc_1872
  ⟨valuation_compatibility_16, place_valuation_condition_3, h_loc_12940, exists_lift_of_jacobian_ne_zero, field_valuation_condition_19, valuation_group_condition, elimination_polynomial, absolute_value_compatibility_18, relation_of_nonmembership, extend_atlas_at_index, abs_value_valuation_condition, traceForm, field_algebra_condition_14,
    exists_homogeneous_substitution, valuation_condition_5, below, valuation_condition_18, inertia_action_of_finite_order, valuation_index_condition_1, finite_valuation_condition_7, h_loc_1872, valued_field_condition_13⟩

end w_arith.ValuedFieldExtensions_5.Val
