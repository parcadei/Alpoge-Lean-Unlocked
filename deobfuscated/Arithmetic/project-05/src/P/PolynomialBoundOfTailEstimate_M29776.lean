module
public import P.IntegralPolynomialSystemCondition_M61311

@[expose] public section

namespace Corollaries_1

theorem polynomial_bound_of_tail_estimate (height_bound_prod : polynomial_density_euler_product_tendsto)
    (h_loc_23868 : polynomial_lattice_condition_2) (hper : number_ring_arithmetic_condition_2) (h_loc_2391 : plane_polynomial_condition_1)
    (h_loc_9115 : separable_derivative_bezout_condition) (hroots : number_field_ideal_condition_4) (hmid : uniform_prime_estimate)
    (h_loc_3813 : polynomial_lifting_condition) (h_loc_16619 : polynomial_system_of_integrality) (htail : specialization_of_lifting_and_system)
    (h_arg_3994 : univariate_admissibility_and_order_transfer) (htop : multivariate_degree_condition_3) :
    weighted_homogeneity_of_integrality_1 := fun h_loc_1568 =>
  htop (h_loc_2391 height_bound_prod h_loc_23868 hper) h_arg_3994 (htail h_loc_9115 (hmid hroots) h_loc_3813 (h_loc_16619 h_loc_1568))

theorem polynomial_relation_of_roots (h_loc_9115 : separable_derivative_bezout_condition)
    (hroots : number_field_ideal_condition_4) (hpos : polynomial_relation_of_ideal_condition) :
    multivariate_polynomial_relation_condition :=
  hpos h_loc_9115 hroots

theorem specialization_of_polynomial_relation (h_loc_24452 : weighted_homogeneity_of_integrality_1)
    (hpos : multivariate_polynomial_relation_condition) (hinf : polynomial_support_condition_25) :
    polynomial_specialization_condition_28 := fun h_loc_1568 =>
  hinf (h_loc_24452 h_loc_1568) hpos

theorem number_ring_bound_of_square_condition (h_loc_24452 : weighted_homogeneity_of_integrality_1)
    (com_102 : auxiliary_dedekind_bound_condition) (hsq : multivariate_coefficient_condition_7) :
    number_ring_arithmetic_bound := fun h_loc_1568 =>
  hsq (h_loc_24452 h_loc_1568) com_102

theorem dedekind_bound_of_polynomial_data (height_bound_prod : polynomial_density_euler_product_tendsto)
    (h_loc_23868 : polynomial_lattice_condition_2) (hper : number_ring_arithmetic_condition_2) (h_loc_2391 : plane_polynomial_condition_1)
    (h_loc_9115 : separable_derivative_bezout_condition) (hroots : number_field_ideal_condition_4) (hmid : uniform_prime_estimate)
    (h_loc_3813 : polynomial_lifting_condition) (h_loc_24360 : polynomial_box_zero_count_bounds) (helim : coprime_system_eliminant_exists)
    (h_arg_12014 : ideal_arithmetic_condition_2) (exists_square_parameter_configuration : ideal_prime_condition)
    (h_arg_10421 : height_upper_bound_of_comparison) (h_le_8751 : finite_place_condition_9)
    (h_loc_11385 : number_field_integrality_condition_5) (h_arg_2659 : finite_place_estimate_of_dedekind_prime) (h_le_2133 : dedekind_uniformity)
    (h_le_849 : log_discr_bound_of_generating_root) (h_loc_24452 : ideal_norm_estimate_of_local_bounds)
    (h_arg_9323 : valuation_sum_bound_of_ideal_norm_estimate) (h_arg_3707 : squarefree_polynomial_content_decomposition)
    (hsep : ideal_bound_condition) (h_arg_1234 : ideal_uniformity_condition)
    (htail : ideal_specialization_condition) (htop : dedekind_height_condition_15) :
    multivariate_polynomial_criterion_52 := fun h_loc_17868 =>
  htop (h_loc_2391 height_bound_prod h_loc_23868 hper)
    (htail (h_arg_1234 (h_arg_10421 (exists_square_parameter_configuration helim (h_arg_12014 h_loc_24360)))
      (h_arg_9323 (hmid hroots) h_loc_3813
        (h_loc_24452 h_le_8751 h_loc_11385 (h_arg_2659 h_loc_17868) h_le_2133 h_le_849))
      h_arg_3707 (hsep h_loc_9115)))

end Corollaries_1
