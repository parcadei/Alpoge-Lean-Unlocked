import P.EquivariantRadialContraction_M86133

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

open IntermediateFieldIndependence_2

theorem block_evaluation_bound (h1 : integral_extension_of_nonsingular_lift_data) (h2 : number_field_valuation_comparison_2) (h3 : independence_of_projective_valuation_bounds) (h4 : polynomial_adjoin_condition_3) (h5 : intermediate_field_polynomial_condition_95) (abv_100 : subspace_degree_of_pairing_cone)
    (h7 : intermediate_field_polynomial_relation) (h_loc_9582 : marked_subalgebra_of_local_global_conditions) (h_loc_102 : intermediate_coordinate_condition) (hlo_156 : intermediate_relation_condition) (h_loc_5274 : prime_ideal_condition_of_finite_submodule) (h12 : valuation_independence_bound_2) (h13 : differential_extension_of_arithmetic_product)
    (h_le_3817 : field_polynomial_system) (h_lt_190 : modular_independence_reduction_2) (h_lt_382 : bounded_valuations_of_tower_hypotheses) (h_loc_7572 : intermediate_field_polynomial_condition_56) (h_le_5742 : intermediate_field_condition_12) :
    Bou_101 → TranscendentalPlaceData.valuation_extension_compatibility_1 → Val.EquivariantRadialContraction → EquivariantRadialContraction := fun c d v =>
  have deriv' : integral_extension_condition_1 := h1 c
  have h_loc_11720 : Fra_100 := h2 c deriv'
  have indep' : Indep := h3 c deriv' h_loc_11720
  have h_loc_3519 : field_polynomial_system_condition_1 := h4 c
  have h_loc_7682 : frame_index_condition := h5
  have subspace_degree_1 : SubspaceDegree := abv_100 c h_loc_11720 indep' h_loc_3519 h_loc_7682
  have h_loc_12736 : exists_place_family_tending_to_order := h7 c h_loc_3519 subspace_degree_1
  have marked_subalgebras : MarkedSubalgebraFamily := h_loc_9582 c h_loc_3519 h_loc_12736
  have h_loc_5903 : padic_abelian_variety_condition := h_loc_102 c d
  have canon' : LevelIndexedCoordinateFamily := hlo_156 c deriv' h_loc_7682 h_loc_5903
  have dim' : ring_prime_ideal_condition := h_loc_5274 c
  have h_loc_12718 : DifferentialExactness := h12 c indep' canon' dim'
  have h_loc_1190 : differential_extension_condition_6 := h13 c canon'
  have h_loc_11614 : intermediate_field_polynomial_condition_10 := h_le_3817 c
  have h_loc_10257 : WeightedSequenceRelations := h_lt_190 v.abs_value_valuation_condition v.traceForm h_loc_12718 h_loc_1190 h_loc_11614
  have product' : intermediate_field_valuation_comparison_1 := h_lt_382
  have exists' : Exists := h_loc_7572 c product'
  have exists_complex_embedding_extension : bombieri_lang_height_hypothesis := h_le_5742 c
  ⟨deriv', h_loc_11720, subspace_degree_1, marked_subalgebras, canon', dim', h_loc_12718, h_loc_1190, h_loc_11614, h_loc_10257, exists', exists_complex_embedding_extension⟩

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds
