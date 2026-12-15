module
public import P.LocalLogBounds_M04352

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound

theorem weierstrass_bound_of_derivative_estimates (h_arg_11751 : period_lattice_avoidance_1) (h_arg_11491 : intermediate_field_degree_bound_5)
    (h_loc_15349 : adjoin_generation_condition) (h_loc_2020 : LocalLogBounds) (h_loc_7044 : polynomial_extension_condition_9)
    (h_loc_2468 : evaluation_in_intermediate_field) (h_arg_5100 : intermediate_polynomial_hypothesis_2) (h_arg_4782 : invariant_eval_in_subfield_1)
    (h_loc_20711 : coefficients_in_intermediate_field) (h_arg_1639 : derivative_norm_lower_bound) : weierstrass_arithmetic_principle :=
  fun h_loc_1631 h_arg_7951 => h_arg_1639 h_loc_1631 h_arg_7951 (h_loc_15349 h_arg_11751 (h_arg_11491 h_arg_11751)) (h_loc_7044 h_loc_2020)
    (h_arg_4782 h_arg_5100 h_loc_2468) h_loc_20711

end Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound
