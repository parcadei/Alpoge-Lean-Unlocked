import P.Ground_M20203

namespace w_arith.IntermediateFieldIndependence_2.Local_1

theorem block_evaluation_bound (h1 : finite_span_condition) (h2 : finite_submodule_generation_condition) (h3 : finite_family_independence_condition) (h4 : finite_family_rank_condition) (h5 : finite_submodule_hypothesis) (abv_100 : prime_ideal_condition_of_finite_submodule)
    (h7 : finite_spanning_family_condition) (h_loc_9582 : mv_polynomial_restriction) (h_loc_102 : residue_matrix_condition_2) (hlo_156 : submodule_generation_bound) (h_loc_5274 : finite_submodule_intersection_condition) (h12 : ground_finite_span_condition) (h13 : lift_of_valuation_and_nonresonance)
    (h_le_3817 : adjoint_spectral_of_integral_extension) (h_lt_190 : finite_span_bound_3) (h_lt_382 : specialization_condition) (h_loc_7572 : ground_span_finiteness_condition) (h_le_5742 : ground_submodule_finiteness_condition) (h_loc_4145 : pairing_cone_and_finite_valuation_criterion)
    (h_le_6587 : subspace_degree_of_pairing_cone) (h21 : finite_family_basis_condition) (h_loc_5346 : phased_congruence_of_interpolation) (G : Ground_1) : CoordinateFrameHypotheses :=
  have sk := h2 G.has_100 (h1 G.has_100)
  have eq_of_power_products_eq := h4 G
  have pow_100 := h5 G eq_of_power_products_eq
  have co := h7 G
  have cl := h_loc_9582 G co
  have un := h_loc_102 G eq_of_power_products_eq co cl
  have fa := hlo_156 G eq_of_power_products_eq co cl un
  have la := h_loc_5274 G h3 eq_of_power_products_eq co fa
  have va := h12 G co la
  have ge := h_loc_4145 G sk co cl pow_100.1 pow_100.2
  have de := h_le_6587 G sk eq_of_power_products_eq ge.1 ge.2
  ⟨sk, h3, pow_100.2, co, fa, h_le_3817 G co la va, h_lt_190 G co cl fa, h_loc_7572 G co fa va (h_lt_382 G co fa), h_le_5742 G co cl fa, de,
    h21 G sk eq_of_power_products_eq (abv_100 G eq_of_power_products_eq) va (h13 G co cl fa) de, h_loc_5346 G.has_100, ge.2, eq_of_power_products_eq, pow_100.1, cl, un, ge.1⟩

end w_arith.IntermediateFieldIndependence_2.Local_1
