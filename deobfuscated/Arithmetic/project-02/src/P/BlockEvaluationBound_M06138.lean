import P.DisjointAverageNormDistBounds_M26994

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

theorem block_evaluation_bound (h1 : corrected_weight_of_matrix_independence) (h2 : valued_basis_condition_1) (h3 : valued_basis_comparison) (h4 : polynomial_pair_of_gauss_factorization) (h5 : valuation_independence_of_coordinate_frame) (abv_100 : valuative_reduction_condition)
    (h7 : valuation_independence_reduction) (h_loc_9582 : independent_family_extension) (h_loc_102 : independent_family_bound_1) (hlo_156 : valuation_independence_bound_2) (h_loc_5274 : extended_family_estimate) (h12 : valuation_frame_condition)
    (h13 : number_field_height_bound_condition) (h_le_3817 : absolute_value_condition_of_radial_contraction_2) (h_lt_190 : weighted_family_condition) (h_lt_382 : local_independence_criterion) (h_loc_7572 : valuation_dimension_bound) (h_le_5742 : weight_cutout_valuation_extension_condition)
    (h_loc_4145 : weighted_dimension_comparison_1) (h_le_6587 : valued_subspace_estimate) (h21 : global_independence_criterion) (G : Ground_1) (K : CoordinateFrameHypotheses) :
    DifferentialExactnessHypotheses ∧ (simultaneous_model_existence_condition → differential_exactness_valuation_condition) :=
  have ev := h1 G.has_100
  have admissible_polynomial_family_estimate := h2 G.has_100 K.skel ev
  have rr := h3 G.has_100 K.skel admissible_polynomial_family_estimate
  have re := h4 G K
  have transfer_invariant_valuation_predicate := h7 G K
  have cn := h_loc_9582 G K transfer_invariant_valuation_predicate
  have definable_of_prime_presentations := hlo_156 G K re cn (h_loc_102 G K transfer_invariant_valuation_predicate) rr
  have mv := h12 G.has_100
  ⟨⟨definable_of_prime_presentations.1, rr, definable_of_prime_presentations.2, h_loc_5274 G K transfer_invariant_valuation_predicate cn, ev, admissible_polynomial_family_estimate, re, abv_100 G K admissible_polynomial_family_estimate re (h5 G K), transfer_invariant_valuation_predicate, cn, mv⟩, fun N =>
    have nu := h_loc_7572 G K N cn
    have hb := h_loc_4145 G mv (h13 G.valuation_group_data) nu h_le_5742
    h21 G mv (h13 G.valuation_group_data) (h_lt_382 G K N cn (h_le_3817 G.has_100) (h_lt_190 G K.gaussSum)) nu h_le_5742 hb (h_le_6587 G mv nu hb)⟩

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
