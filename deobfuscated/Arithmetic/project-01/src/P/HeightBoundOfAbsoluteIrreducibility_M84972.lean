import P.HeightEstimateOfNonsingularPoint_M93655
import P.ArithmeticPolynomialEvaluationOfCore_M27744
import P.InfinitePlaceCoordinateBound_M37371

namespace w_arith.FixedDegree_1

theorem height_bound_of_absolute_irreducibility (hz : polynomial_height_condition_14) (hh : is_absolutely_irreducible) (hb : multivariate_height_bound) (hfc : is_algebraic_set) (hn : arithmetic_polynomial_degree_condition) (hfi : is_polynomial_locus)
    (hu : arithmetic_polynomial_height_condition) (he : has_projective_point_1) (hrel : has_affine_point) (hinf : infinite_place_coordinate_bound_1) (hfin : is_polynomial_constraint)
    (height_one_of_maximal_1 : core_conclusion) (hg : infinite_place_coordinate_hypothesis) (hm : arithmetic_polynomial_evaluation_of_core) (hx : polynomial_height_bound_1) (product_index_transfer : arithmetic_polynomial_coefficient_condition) (h_loc_15568 : place_selection_height_lower_bound) : number_field_polynomial_bound_9 := fun hF =>
  height_estimate_of_nonsingular_point hz hh hb hfc hn hfi hu he hrel
    (hinf hF) hfin (height_one_of_maximal_1 hF) (hg hF) (hm hF) hx product_index_transfer h_loc_15568 hF

end w_arith.FixedDegree_1
