module
public import P.AnalyticTruncationOrder_M64584

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily

theorem directional_derivative_exponential_estimate (formHeight_1 : directional_derivative_vanishing_of_slope_tests) (h_arg_2918 : analytic_at_period_matrix_sum_off_lattice)
    (h_loc_24474 : is_analytic_differential) (h_arg_3543 : lattice_function_condition) (h_arg_210 : analytic_differential_condition_36)
    (h_loc_2468 : theta_frame_condition_1) (h_arg_10377 : analytic_product_bound) (h_loc_25078 : analytic_estimate_condition_1)
    (h_arg_8552 : directional_derivative_bound) (h_arg_7173 : analytic_order_condition_3) (h_arg_6021 : period_transformation_condition)
    (h_loc_5159 : derivative_exponential_decay) (h_arg_13276 : exists_integral_vanishing_combination) : weierstrass_point_condition :=
  fun h_arg_4340 h_le_7493 h_arg_11119 h_arg_9719 =>
    h_arg_13276 formHeight_1 h_arg_2918 h_loc_24474 h_arg_9719 (h_arg_10377 h_loc_2468) h_arg_7173
      (h_loc_5159 (h_arg_210 h_arg_4340 h_le_7493) (h_arg_10377 h_loc_2468) (h_loc_25078 h_loc_24474) (h_arg_8552 h_arg_2918 h_loc_24474 h_arg_3543)
        h_arg_6021) h_arg_11119

end Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily
