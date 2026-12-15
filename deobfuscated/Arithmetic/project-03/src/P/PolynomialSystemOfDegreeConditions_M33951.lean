module
public import P.PolynomialConditionOfMatrixCondition_M22513
public import P.ThetaFrameLocus_M78757

@[expose] public section

namespace w_arith.AbelianHeights_1

theorem polynomial_system_of_degree_conditions (hA : siegel_transform_action_laws) (hM : mv_polynomial_degree_condition_6)
    (hD : exists_siegel_transform_max_im_det) (hR : polynomial_reduction_of_degree_and_repr) (h_mem_862 : polynomial_elimination_condition_66)
    (h_arg_14177 : mv_polynomial_filtration_condition) (hN : exists_ne_zero_theta_value) (hT : polynomial_action_condition)
    (hS : polynomial_relation_condition_8) (h_loc_9872 : polynomial_interpolation_hypothesis)
    (h_loc_8922 : polynomial_relation_degree_condition) (hF : polynomial_support_condition_9)
    (h_arg_6247 : multivariate_polynomial_relation_14) (h_loc_8545 : polynomial_relation_condition_54) (h_loc_2800 : elimination_polynomial_continuity_condition)
    (hJC : polynomial_degree_condition_118) (hJP : polynomial_complexity_condition_4) (h_loc_22387 : period_relation_integral_continuity_condition)
    (h_arg_7426 : polynomial_family_condition_9) (hG : smooth_map_condition_2)
    (h_loc_14094 : nonvanishing_locus_dense_in_zero_locus) (hH : differentiability_condition_8)
    (hL : smoothness_condition_1) (h_loc_10337 : differential_continuity_of_smoothness_1) (hI : continuous_differential_condition_5)
    (h_loc_5635 : polynomial_family_condition_4) : theta_frame_locus_of_rank_witness :=
  h_loc_5635 (hJP hS h_loc_8545) (h_arg_7426 h_loc_22387)
    (combined_polynomial_criterion hA hM hD hR h_mem_862 h_arg_14177 hN hT hS h_loc_9872 h_loc_8922 hF) hS h_loc_8545
    (hJC hA (polynomial_condition_of_matrix_condition hA hM hD hR) h_loc_2800 hS h_loc_8545 h_arg_6247) hG h_loc_14094 (h_loc_10337 hH hL) hI

theorem continuous_integral_of_polynomial_conditions (blo_104 : theta_frame_locus_of_rank_witness) (hH : exists_nonzero_level_two_theta_value)
    (hC : polynomial_degree_of_system_condition) (hO : polynomial_locus_condition_2) : generic_period_frame_parametrization :=
  hO blo_104 (polynomial_degree_of_matrix_conditions hH hC)

end w_arith.AbelianHeights_1
