import P.ExistsChartForParameterFiber_M12966

namespace w_arith.FixedDegree_1

theorem reduction_of_auxiliary_conditions (chain : filtered_submodule_of_generators) (mono : is_polynomial_relation) (prime_finite_criterion : map_of_equiv_add_smul_one_eq_shift)
    (change : witt_coefficient_submodule_membership) (weight : polynomial_evaluation_condition_32) (degree : normalized_index_sum) (witt_transform_of_linear_independent : polynomial_exponent_bound_mono_1)
    (coeff_map_add_smul_mem_witt_eval_submodule : is_polynomial_specialization_1) (h_arg_10663 : polynomial_degree_condition_115) (top : polynomial_degree_of_elimination_conditions) (indexed_block_matrix : parameter_fiber_polynomial_representation)
    (local_derivation_defect : polynomial_parameter_transfer) (local_exponent_sum_sub_correction : fixed_degree_polynomial_transfer) (inverse : polynomial_degree_condition_48) (exists_supported_symplectic_reduction : auxiliary_polynomial_reduction)
    (shift : mv_polynomial_identity) (step : auxiliary_estimate_of_growth) (finite_encoding_criterion : parameter_fiber_polynomial_interpolation) (exists_uniform_bound_of_induction : absolute_growth_of_uniform_polynomial_bound) :
    absolute_value_growth_of_degree_bound := by
  intro span linear exists_universal_chart_overlap normal exists_chart_for_parameter_fiber matrix_entry_poly G hG
  have inv := inverse span
  exact exists_uniform_bound_of_induction chain span weight coeff_map_add_smul_mem_witt_eval_submodule h_arg_10663 degree
    (step span exists_universal_chart_overlap weight (top span normal mono weight h_arg_10663)
      (local_exponent_sum_sub_correction span linear exists_universal_chart_overlap matrix_entry_poly weight (indexed_block_matrix span exists_chart_for_parameter_fiber witt_transform_of_linear_independent weight)
        (local_derivation_defect span linear change))
      (exists_supported_symplectic_reduction span linear change inv))
    (shift span linear prime_finite_criterion weight inv) G (finite_encoding_criterion span degree G hG)

end w_arith.FixedDegree_1
