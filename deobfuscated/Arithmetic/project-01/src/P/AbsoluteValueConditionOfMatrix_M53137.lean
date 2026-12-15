import P.FinitePlaceMatrixBound_M47764

namespace w_arith.FixedDegree_1

theorem absolute_value_condition_of_matrix (hA : finite_place_approximation_integral_elsewhere) (hP : is_invertible_matrix)
    (hU : has_full_rank) (hB : finite_place_bordered_matrix_factorization) (hE : elimination_polynomial_at_none)
    (h_loc_6968 : finite_place_number_field_matrix_condition) (h_loc_16225 : finite_place_bound_matrix_condition) (hIM : exists_nonsingular_row_minor)
    (projective_scalar_extension : maximal_minor_row_expansion) (h_loc_21044 : local_matrix_estimate) (h_loc_3728 : matrix_specialization_bound) :
    exp_neg_le_subgroup_index_of_minor_bounds :=
  h_loc_3728 (h_loc_21044 hIM projective_scalar_extension) (h_loc_16225 hA (h_loc_6968 hP hU hB hE))

theorem lattice_embedding_of_matrix_bounds (hF : matrix_denominator_condition) (hB : absolute_value_estimate_of_matrix_denominator) :
    lattice_embedding_estimate :=
  fun _ => hB hF

end w_arith.FixedDegree_1
