module
public import P.ValuativeRankOneBounds_M72248

@[expose] public section

namespace w_arith.AbelianHeights_1

theorem polynomial_criterion_of_sparse_rules (h_le_5282 : sparse_polynomial_rules) (exists_bounded_lattice_generators_1 : exists_list_representation_of_ideal_mem)
    (hsep : intermediate_field_chart_condition) (house_zero_2 : intermediate_field_chart_bound)
    (hme_109 : exists_algebraic_linear_generator) (hdom : cleared_coordinates_and_derivative_bezout)
    (h_loc_8965 : field_generation_of_extension_and_descent) (coefficient_linear_map_3 : polynomial_degree_condition_18)
    (h_arg_7024 : polynomial_coefficient_bound_4) (h_exists_135 : field_stability_of_degree_and_coeff_bounds)
    (h_loc_16015 : field_evaluation_condition_1) (h_loc_4981 : field_coefficient_condition)
    (hcomplete : specialization_of_sparse_polynomial_rules) : polynomial_specialization_condition_44 :=
  hcomplete h_le_5282 exists_bounded_lattice_generators_1
    (h_loc_4981 h_le_5282 exists_bounded_lattice_generators_1 (h_loc_16015 hsep house_zero_2 (h_loc_8965 hme_109 hdom) (h_exists_135 coefficient_linear_map_3 h_arg_7024)))

end w_arith.AbelianHeights_1
