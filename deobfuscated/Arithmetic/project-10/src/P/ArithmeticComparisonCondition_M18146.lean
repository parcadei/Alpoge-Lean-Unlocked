module
public import P.CurveLseriesCondition_M07184
public import P.GaloisApproximationBound_M15497

@[expose] public section

namespace Corollaries_1

def arithmetic_comparison_condition_2 : Prop :=
  period_ratio_numerator_bound → weierstrass_uniformity → weierstrass_height_condition_4 → elliptic_series_condition_1 → weierstrass_analytic_condition →
    l_series_growth_condition

def conductor_factorization_condition : Prop := szpiro_bound_condition_4 → l_series_analytic_condition

def analytic_comparison_condition_2 : Prop :=
  cusp_form_derivative_bound_at_one → szpiro_condition_1 → entire_derivative_bound_at_one → weierstrass_size_twelfth_root_bound → two_cubic_hypothesis → sharp_szpiro_conjecture →
    weierstrass_uniformity → weierstrass_height_condition_4 → elliptic_series_condition_1 → weierstrass_analytic_condition → admissible_weierstrass_coefficients →
      l_series_uniform_condition

def height_comparison_condition_3 : Prop := weierstrass_polynomial_condition → curve_lseries_condition_1

def global_comparison_condition_2 : Prop :=
  szpiro_pairing_condition → uniform_error_of_szpiro_bound → finite_place_order_hypothesis → szpiro_bound_of_conjecture_and_uniform_error → l_series_estimate_condition

end Corollaries_1
