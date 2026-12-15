module
public import P.WeightedLinearOperator_M29572

@[expose] public section

namespace w_arith.PolynomialMeasure_10.FixedPairDecomposition

theorem polynomial_dimension_corollary (V : ℕ → ℕ) (bound : nat_sequence_growth_condition V) (polynomial_matrix_ring_spec : eval_eval_shift)
    (finite_polynomial_matrix_spec : polynomial_matrix_estimate_2) (h_arg_1421 : absolute_irreducibility_shift_condition) (matrix_polynomial_spec : curve_genus_shift_condition)
    (bivariate_evaluation_holds : bivariate_evaluation) (bivariate_degree_estimate : bivariate_total_degree_bound) (jacobian_minor_criterion_1 : plane_curve_dimension_bound)
    (h_arg_87 : polynomial_solutions_constant) (h_arg_8793 : polynomial_krull_dimension_bound_2) : polynomial_degree_growth_1 V :=
  h_arg_8793 V bound polynomial_matrix_ring_spec finite_polynomial_matrix_spec h_arg_1421 matrix_polynomial_spec bivariate_evaluation_holds bivariate_degree_estimate jacobian_minor_criterion_1 h_arg_87

theorem polynomial_estimate_of_dedekind_growth (V : ℕ → ℕ) (bound : nat_sequence_growth_condition V) (polynomial_matrix_ring_spec : eval_eval_shift)
    (finite_polynomial_matrix_spec : polynomial_matrix_estimate_2) (h_arg_1421 : absolute_irreducibility_shift_condition) (matrix_polynomial_spec : curve_genus_shift_condition)
    (bivariate_evaluation_holds : bivariate_evaluation) (bivariate_degree_estimate : bivariate_total_degree_bound) (jacobian_minor_criterion_1 : plane_curve_dimension_bound)
    (h_arg_87 : polynomial_solutions_constant) (h_arg_8793 : polynomial_krull_dimension_bound_2) (uniform_bombieri_lang_1 : binary_polynomial_property) :
    polynomial_matrix_hypothesis :=
  uniform_bombieri_lang_1 V (polynomial_dimension_corollary V bound polynomial_matrix_ring_spec finite_polynomial_matrix_spec h_arg_1421 matrix_polynomial_spec bivariate_evaluation_holds
    bivariate_degree_estimate jacobian_minor_criterion_1 h_arg_87 h_arg_8793)

theorem bivariate_bound_of_dedekind_growth (V : ℕ → ℕ) (bound : nat_sequence_growth_condition V) (bivariate_evaluation_holds : bivariate_evaluation)
    (bivariate_degree_estimate : bivariate_total_degree_bound) (jacobian_minor_criterion_1 : plane_curve_dimension_bound) (h_arg_87 : polynomial_bound_hypothesis_2)
    (h_arg_9958 : krull_dimension_condition) : polynomial_growth_condition_44 V :=
  h_arg_9958 V bound bivariate_evaluation_holds bivariate_degree_estimate jacobian_minor_criterion_1 h_arg_87

theorem matrix_polynomial_condition_of_growth (V : ℕ → ℕ) (bound : nat_sequence_growth_condition V) (bivariate_evaluation_holds : bivariate_evaluation)
    (bivariate_degree_estimate : bivariate_total_degree_bound) (jacobian_minor_criterion_1 : plane_curve_dimension_bound) (h_arg_87 : polynomial_bound_hypothesis_2)
    (h_arg_9958 : krull_dimension_condition) (uniform_bombieri_lang_1 : binary_specialization_property) : matrix_polynomial_condition :=
  uniform_bombieri_lang_1 V (bivariate_bound_of_dedekind_growth V bound bivariate_evaluation_holds bivariate_degree_estimate jacobian_minor_criterion_1 h_arg_87 h_arg_9958)

end w_arith.PolynomialMeasure_10.FixedPairDecomposition
