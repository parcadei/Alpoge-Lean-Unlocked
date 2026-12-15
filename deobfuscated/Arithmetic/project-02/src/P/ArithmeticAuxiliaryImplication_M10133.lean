import P.NumberFieldCoordinateConditions_M09847

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

theorem arithmetic_auxiliary_implication (h1 : absolute_height_comparison_1) (h2 : finite_bound_of_radial_contraction_1) (h3 : height_normalization_of_radial_contraction) (h4 : polynomial_elimination_auxiliary_condition) (h5 : absolute_height_restriction) (abv_100 : absolute_height_lower_bound)
    (h7 : absolute_height_upper_bound) (h_loc_9582 : absolute_height_sum_bound) (h_loc_102 : polynomial_degree_of_modulus_approximation) (hlo_156 : absolute_height_power_bound) (h_loc_5274 : polynomial_height_of_modulus_approximation) (h12 : absolute_height_inverse_bound)
    (h13 : absolute_value_condition_of_radial_contraction_2) (h_le_3817 : absolute_height_local_bound) (h_lt_190 : global_height_bound_of_place_comparisons) (h_lt_382 : absolute_height_degree_bound) (h_loc_7572 : absolute_height_coefficient_bound) (h_le_5742 : absolute_height_field_bound)
    (h_loc_4145 : height_comparison_of_coordinate_bounds) (h_le_6587 : absolute_height_finiteness) (h21 : absolute_value_bound_of_uniform_height_bound) (c : IntermediateFieldIndependence_2.Bou_101) (p : AbsoluteValueExtensionLaws) (v : Val.EquivariantRadialContraction)
    (n : Val.absolute_value_compatibility) (q : laurent_order_condition_2) : ArchimedeanFormConditions :=
  ⟨h4 c, h5 (h1 c p) (h4 c), h7 c v n, h_loc_102 v (h4 c) abv_100 (h7 c v n) h_loc_9582, h_loc_5274 v abv_100 (h7 c v n) (hlo_156 v),
    h21 p v (h_loc_4145 v q (h3 p v (h2 v)) (h_loc_7572 v (h4 c)) (h_le_5742 p (h1 c p)))
      (h_le_6587 v (h1 c p) (h4 c) (h_lt_190 p (h4 c) (hlo_156 v) (h12 v (h2 v)) (h13 v) (h_le_3817 v)) (h_lt_382 v))⟩

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
