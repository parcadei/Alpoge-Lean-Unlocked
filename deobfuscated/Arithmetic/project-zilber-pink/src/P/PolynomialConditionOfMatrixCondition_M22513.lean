module
public import P.PeriodFrameValue_M35908

@[expose] public section

namespace w_arith.AbelianHeights_1

theorem polynomial_condition_of_matrix_condition (hA : siegel_transform_action_laws) (hM : mv_polynomial_degree_condition_6)
    (hD : exists_siegel_transform_max_im_det) (hR : polynomial_reduction_of_degree_and_repr) : multivariate_polynomial_condition_70 :=
  hR hA hM hD

theorem matrix_finset_of_polynomial (hA : siegel_transform_action_laws)
    (h_mem_862 : polynomial_elimination_condition_66) (hS : mv_polynomial_filtration_condition) (hN : exists_ne_zero_theta_value)
    (hT : polynomial_action_condition) : polynomial_factor_condition_6 :=
  hT hA h_mem_862 hS hN

theorem polynomial_family_bound_of_matrix_group (hA : siegel_transform_action_laws) (hM : mv_polynomial_degree_condition_6)
    (hD : exists_siegel_transform_max_im_det) (hR : polynomial_reduction_of_degree_and_repr) (h₁ : polynomial_elimination_condition_66) (h₂ : mv_polynomial_filtration_condition)
    (h₃ : polynomial_specialization_condition_117) (h₄ : shifted_gaussian_lattice_sum_tail_bound) (h₅ : polynomial_map_condition_1)
    (hT : theta_transformation_law_iff_siegel_transform_1) (hP : polynomial_image_condition_2) : theta_mem_span_of_large_levels :=
  hP hA (polynomial_condition_of_matrix_condition hA hM hD hR) (h₅ h₁ h₂ h₃ h₄) hT

theorem combined_polynomial_criterion (hA : siegel_transform_action_laws)
    (hM : mv_polynomial_degree_condition_6) (hD : exists_siegel_transform_max_im_det) (hR : polynomial_reduction_of_degree_and_repr)
    (h_mem_862 : polynomial_elimination_condition_66) (h_arg_14177 : mv_polynomial_filtration_condition) (hN : exists_ne_zero_theta_value) (hT : polynomial_action_condition)
    (hS : polynomial_relation_condition_8) (h_loc_9872 : polynomial_interpolation_hypothesis)
    (h_loc_8922 : polynomial_relation_degree_condition) (hF : polynomial_support_condition_9) :
    mv_polynomial_relation_condition_1 :=
  hF hA (polynomial_condition_of_matrix_condition hA hM hD hR) h_loc_9872
    (h_loc_8922 hA (matrix_finset_of_polynomial hA h_mem_862 h_arg_14177 hN hT) hS)

theorem local_polynomial_matrix_estimate (hA : siegel_transform_action_laws) (hM : mv_polynomial_degree_condition_6)
    (hD : exists_siegel_transform_max_im_det) (hR : polynomial_reduction_of_degree_and_repr) (h_mem_862 : polynomial_elimination_condition_66) (h_arg_14177 : mv_polynomial_filtration_condition)
    (hN : exists_ne_zero_theta_value) (hT : polynomial_action_condition)
    (hS : polynomial_relation_condition_8) (h_loc_9872 : polynomial_interpolation_hypothesis)
    (h_loc_8922 : polynomial_relation_degree_condition) (hF : polynomial_support_condition_9)
    (h_arg_6247 : multivariate_polynomial_relation_14) (hC : bivariate_polynomial_condition_3) (hP : polynomial_elimination_condition_47)
    (h_loc_10579 : polynomial_relation_elimination_condition) (hG : smooth_map_condition_2) (int_109 : nonvanishing_locus_dense_in_zero_locus)
    (hH : differentiability_condition_8) (hL : smoothness_condition_1)
    (h_loc_10337 : differential_continuity_of_smoothness_1) (hI : continuous_differential_condition_5) (h_loc_5635 : polynomial_reduction_condition_23) :
    polynomial_chart_condition_1 :=
  h_loc_5635 (hP hS) h_loc_10579
    (combined_polynomial_criterion hA hM hD hR h_mem_862 h_arg_14177 hN hT hS h_loc_9872 h_loc_8922 hF) hS
    (hC hA (polynomial_condition_of_matrix_condition hA hM hD hR)
      (matrix_finset_of_polynomial hA h_mem_862 h_arg_14177 hN hT) hS h_arg_6247) hG int_109 (h_loc_10337 hH hL) hI

theorem polynomial_degree_of_matrix_conditions (hH : exists_nonzero_level_two_theta_value)
    (hO : polynomial_degree_of_system_condition) : mv_polynomial_degree_condition_4 :=
  hO hH

theorem local_polynomial_matrix_reduction (hA : siegel_transform_action_laws) (hM : mv_polynomial_degree_condition_6)
    (hD : exists_siegel_transform_max_im_det) (hR : polynomial_reduction_of_degree_and_repr) (h_mem_862 : polynomial_elimination_condition_66) (h_arg_14177 : mv_polynomial_filtration_condition)
    (hN : exists_ne_zero_theta_value) (hT : polynomial_action_condition)
    (hS : polynomial_relation_condition_8) (h_loc_9872 : polynomial_interpolation_hypothesis)
    (h_loc_8922 : polynomial_relation_degree_condition) (hF : polynomial_support_condition_9)
    (h_arg_6247 : multivariate_polynomial_relation_14) (h_loc_4524 : exists_nonzero_level_two_theta_value) (h_mem_2241 : mv_polynomial_elimination_hypothesis)
    (h_le_3826 : period_polynomial_span_condition) (int_109 : period_frame_interpolation_condition)
    (hBC : period_frame_vanishing_condition) (h_le_5717 : polynomial_divisibility_condition)
    (h_arg_4801 : exists_nonzero_relation_mod_rank_ideal) (hG : smooth_map_condition_2)
    (h_loc_14094 : nonvanishing_locus_dense_in_zero_locus) (hH : differentiability_condition_8)
    (hL : smoothness_condition_1) (h_loc_10337 : differential_continuity_of_smoothness_1) (hI : continuous_differential_condition_5)
    (h_loc_5635 : polynomial_multiplicity_condition) : period_frame_polynomial_span_condition :=
  h_loc_5635 (h_le_5717 h_mem_2241) h_arg_4801
    (combined_polynomial_criterion hA hM hD hR h_mem_862 h_arg_14177 hN hT hS h_loc_9872 h_loc_8922 hF)
    (int_109 hA (polynomial_condition_of_matrix_condition hA hM hD hR)
      (matrix_finset_of_polynomial hA h_mem_862 h_arg_14177 hN hT) h_mem_2241 h_le_3826) hS h_mem_2241
    (hBC hA (polynomial_condition_of_matrix_condition hA hM hD hR)
      (matrix_finset_of_polynomial hA h_mem_862 h_arg_14177 hN hT) h_mem_2241 h_arg_6247 h_loc_4524)
    hG h_loc_14094 (h_loc_10337 hH hL) hI

end w_arith.AbelianHeights_1
