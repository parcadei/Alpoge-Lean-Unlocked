module
public import P.WeierstrassConditionOfPrimeLogBounds_M73549
public import P.ShortWeierstrassCurve_M17592
public import P.WeierstrassLogBoundOfEstimates_M77467

@[expose] public section

namespace Corollaries_1

theorem prime_set_bound_of_log_bounds (hH : weierstrass_polynomial_condition_12) (hF : weierstrass_polynomial_condition_11) (hC : weierstrass_polynomial_condition_10)
    (hA : weierstrass_polynomial_condition_9) (hI : weierstrass_word_linear_independence) (analytic_norm_bound_eq : weierstrass_polynomial_condition_transfer)
    (matrix_geometry_eq : weierstrass_polynomial_condition_14) (hN : weierstrass_equation_condition_1) (hU : prime_log_sum_condition)
    (hL : prime_log_growth_condition) (hP : prime_log_estimate_1) : weierstrass_prime_log_sum_bound :=
  finite_prime_condition_of_weierstrass hH hF hC hA hI analytic_norm_bound_eq matrix_geometry_eq hN (weierstrass_condition_of_prime_log_bounds hU hL hP)

theorem prime_conditions_of_valuation (h0 : padic_curve_condition) (h1 : weierstrass_padic_condition_1)
    (h2 : weierstrass_valuation_hypothesis) (hB : weierstrass_local_valuation_condition) :
    finite_prime_weierstrass_polynomial_condition ∧ weierstrass_relation_condition ∧ weierstrass_height_condition :=
  hB h0 (h1 h0) (h2 h0)

theorem weierstrass_polynomial_estimate_1 (hH : weierstrass_polynomial_condition_12) (hF : weierstrass_polynomial_condition_11) (hC : weierstrass_polynomial_condition_10)
    (hA : weierstrass_polynomial_condition_9) (hI : weierstrass_word_linear_independence) (analytic_norm_bound_eq : weierstrass_polynomial_condition_transfer)
    (matrix_geometry_eq : weierstrass_polynomial_condition_14) (hN : weierstrass_equation_condition_1) (hU : prime_log_sum_condition)
    (hL : prime_log_growth_condition) (hP : prime_log_estimate_1) (h_loc_17484 : prime_log_condition_2)
    (h0 : padic_curve_condition) (h1 : weierstrass_padic_condition_1) (h2 : weierstrass_valuation_hypothesis)
    (hB : weierstrass_local_valuation_condition) (hS : weierstrass_polynomial_hypothesis) (hE : large_height_nontorsion_bound_reduction)
    (hle_121 : uniform_nontorsion_bound_of_large_height_bound) : weierstrass_polynomial_of_szpiro :=
  have h_loc_20694 := prime_conditions_of_valuation h0 h1 h2 hB
  weierstrass_condition_of_auxiliary_condition hH (h_loc_17484 hH.1 hF hC hA)
    (prime_set_bound_of_log_bounds hH hF hC hA hI analytic_norm_bound_eq matrix_geometry_eq hN hU hL hP) h_loc_20694.1 h_loc_20694.2.1 h_loc_20694.2.2 hS
    hE hle_121

theorem integer_estimate_of_weierstrass_bounds (hH : weierstrass_polynomial_condition_12) (hF : weierstrass_polynomial_condition_11) (hC : weierstrass_polynomial_condition_10)
    (hA : weierstrass_polynomial_condition_9) (hI : weierstrass_word_linear_independence) (analytic_norm_bound_eq : weierstrass_polynomial_condition_transfer)
    (matrix_geometry_eq : weierstrass_polynomial_condition_14) (hN : weierstrass_equation_condition_1) (hU : prime_log_sum_condition)
    (hL : prime_log_growth_condition) (hP : prime_log_estimate_1) (h_loc_17484 : prime_log_condition_2)
    (h0 : padic_curve_condition) (h1 : weierstrass_padic_condition_1) (h2 : weierstrass_valuation_hypothesis)
    (hB : weierstrass_local_valuation_condition) (hS : weierstrass_polynomial_hypothesis) (hE : large_height_nontorsion_bound_reduction)
    (hle_121 : uniform_nontorsion_bound_of_large_height_bound) (hD : weierstrass_polynomial_condition_8) : weierstrass_polynomial_condition_22 :=
  weierstrass_polynomial_condition_of_descent
    (weierstrass_polynomial_estimate_1 hH hF hC hA hI analytic_norm_bound_eq matrix_geometry_eq hN hU hL hP h_loc_17484 h0 h1 h2 hB hS hE hle_121) hD

theorem integer_estimate_of_weierstrass_bounds_1 (hH : weierstrass_polynomial_condition_12) (hF : weierstrass_polynomial_condition_11) (hC : weierstrass_polynomial_condition_10)
    (hA : weierstrass_polynomial_condition_9) (hI : weierstrass_word_linear_independence) (analytic_norm_bound_eq : weierstrass_polynomial_condition_transfer)
    (matrix_geometry_eq : weierstrass_polynomial_condition_14) (hN : weierstrass_equation_condition_1) (hU : prime_log_sum_condition)
    (hL : prime_log_growth_condition) (hP : prime_log_estimate_1) (h_loc_17484 : prime_log_condition_2)
    (h0 : padic_curve_condition) (h1 : weierstrass_padic_condition_1) (h2 : weierstrass_valuation_hypothesis)
    (hB : weierstrass_local_valuation_condition) (hS : weierstrass_polynomial_hypothesis) (hT : weierstrass_form_condition)
    (h_loc_8485 : weierstrass_multivariate_condition) (h_loc_9872 : szpiro_pair_scaling_spec) (projective_residue_value_3 : weierstrass_polynomial_of_coordinate_conditions) :
    weierstrass_polynomial_condition_13 :=
  have h_loc_20694 := prime_conditions_of_valuation h0 h1 h2 hB
  weierstrass_condition_of_local_estimate hH (h_loc_17484 hH.1 hF hC hA)
    (prime_set_bound_of_log_bounds hH hF hC hA hI analytic_norm_bound_eq matrix_geometry_eq hN hU hL hP) h_loc_20694.1 h_loc_20694.2.1 h_loc_20694.2.2 hS
    hT h_loc_8485 h_loc_9872 projective_residue_value_3

theorem integer_condition_of_valuation_bounds (hH : weierstrass_polynomial_condition_12) (hF : weierstrass_polynomial_condition_11)
    (hC : weierstrass_polynomial_condition_10) (hA : weierstrass_polynomial_condition_9) (hI : weierstrass_word_linear_independence) (analytic_norm_bound_eq : weierstrass_polynomial_condition_transfer)
    (matrix_geometry_eq : weierstrass_polynomial_condition_14) (hN : weierstrass_equation_condition_1) (hU : prime_log_sum_condition)
    (hL : prime_log_growth_condition) (hP : prime_log_estimate_1) (h_loc_17484 : prime_log_condition_2)
    (h0 : padic_curve_condition) (h1 : weierstrass_padic_condition_1) (h2 : weierstrass_valuation_hypothesis)
    (hB : weierstrass_local_valuation_condition) (hS : weierstrass_polynomial_hypothesis) (hT : weierstrass_form_condition)
    (h_loc_8485 : weierstrass_multivariate_condition) (h_loc_9872 : szpiro_pair_scaling_spec) (projective_residue_value_3 : weierstrass_polynomial_of_coordinate_conditions)
    (h_loc_10044 : curve_condition_of_torsion_order_bound) : weierstrass_coordinate_condition_3 :=
  weierstrass_polynomial_auxiliary_bound
    (integer_estimate_of_weierstrass_bounds_1 hH hF hC hA hI analytic_norm_bound_eq matrix_geometry_eq hN hU hL hP h_loc_17484 h0 h1 h2 hB hS
      hT h_loc_8485 h_loc_9872 projective_residue_value_3) hF h_loc_10044

theorem integer_bound_of_prime_log_estimates (hH : weierstrass_polynomial_condition_12) (hF : weierstrass_polynomial_condition_11)
    (hC : weierstrass_polynomial_condition_10) (hA : weierstrass_polynomial_condition_9) (hI : weierstrass_word_linear_independence) (analytic_norm_bound_eq : weierstrass_polynomial_condition_transfer)
    (matrix_geometry_eq : weierstrass_polynomial_condition_14) (hN : weierstrass_equation_condition_1) (hU : prime_log_sum_condition)
    (hL : prime_log_growth_condition) (hP : prime_log_estimate_1) (h_loc_17484 : prime_log_condition_2)
    (h0 : padic_curve_condition) (h1 : weierstrass_padic_condition_1) (h2 : weierstrass_valuation_hypothesis)
    (hB : weierstrass_local_valuation_condition) (hS : weierstrass_polynomial_hypothesis) (hE : large_height_nontorsion_bound_reduction)
    (hle_121 : uniform_nontorsion_bound_of_large_height_bound) (hT : weierstrass_form_condition)
    (h_loc_8485 : weierstrass_multivariate_condition) (h_loc_9872 : szpiro_pair_scaling_spec) (projective_residue_value_3 : weierstrass_polynomial_of_coordinate_conditions)
    (h_loc_10044 : curve_condition_of_torsion_order_bound) (hInt : weierstrass_equation_condition) : weierstrass_polynomial_criterion_2 :=
  weierstrass_polynomial_criterion hH (h_loc_17484 hH.1 hF hC hA)
    (weierstrass_polynomial_estimate_1 hH hF hC hA hI analytic_norm_bound_eq matrix_geometry_eq hN hU hL hP h_loc_17484 h0 h1 h2 hB hS hE hle_121)
    (integer_condition_of_valuation_bounds hH hF hC hA hI analytic_norm_bound_eq matrix_geometry_eq hN hU hL hP h_loc_17484 h0 h1 h2 hB hS
      hT h_loc_8485 h_loc_9872 projective_residue_value_3 h_loc_10044) hInt

theorem integer_reduction_of_valuation_bounds (hH : weierstrass_polynomial_condition_12) (hF : weierstrass_polynomial_condition_11)
    (hC : weierstrass_polynomial_condition_10) (hA : weierstrass_polynomial_condition_9) (hI : weierstrass_word_linear_independence) (analytic_norm_bound_eq : weierstrass_polynomial_condition_transfer)
    (matrix_geometry_eq : weierstrass_polynomial_condition_14) (hN : weierstrass_equation_condition_1) (hU : prime_log_sum_condition)
    (hL : prime_log_growth_condition) (hP : prime_log_estimate_1) (h_loc_17484 : prime_log_condition_2)
    (h0 : padic_curve_condition) (h1 : weierstrass_padic_condition_1) (h2 : weierstrass_valuation_hypothesis)
    (hB : weierstrass_local_valuation_condition) (hS : weierstrass_polynomial_hypothesis) (hE : large_height_nontorsion_bound_reduction)
    (hle_121 : uniform_nontorsion_bound_of_large_height_bound) (hSM : weierstrass_log_condition) (hM : finite_place_order_hypothesis)
    (hV : weierstrass_variable_change_affine_x) (h_loc_19655 : rat_affine_log_height_difference_bound)
    (hMin : weierstrass_log_bound_condition) : weierstrass_log_condition_3 :=
  weierstrass_log_bound_of_estimates
    (weierstrass_polynomial_estimate_1 hH hF hC hA hI analytic_norm_bound_eq matrix_geometry_eq hN hU hL hP h_loc_17484 h0 h1 h2 hB hS hE hle_121)
    hSM hM hV hH h_loc_19655 hMin

end Corollaries_1
