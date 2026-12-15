module
public import P.CurveLinearIndependenceCondition_M91306

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

theorem finite_condition_of_analytic_and_dedekind (h_arg_5368 : continuous_chart_condition) (h_loc_6431 : continuous_derivative_condition_2) (h_arg_11794 : upper_half_plane_mass_slash_equivariance)
    (h_arg_3572 : elliptic_uniformization_condition) (h_arg_4869 : number_field_ideal_condition_12) : admissible_growth_function :=
  h_arg_4869 h_arg_5368 h_loc_6431 h_arg_11794 h_arg_3572

theorem l_series_of_invariance (h_loc_15089 : elliptic_series_condition_1) (h_arg_5368 : continuous_chart_condition)
    (h_loc_6431 : continuous_derivative_condition_2) (h_arg_11794 : upper_half_plane_mass_slash_equivariance) (h_arg_3572 : elliptic_uniformization_condition) (h_arg_4869 : number_field_ideal_condition_12)
    (hInv : elliptic_l_series_bound) (h_arg_1949 : weierstrass_l_series_hypothesis) : curve_lseries_condition :=
  h_arg_1949 h_loc_15089 (finite_condition_of_analytic_and_dedekind h_arg_5368 h_loc_6431 h_arg_11794 h_arg_3572 h_arg_4869) hInv

theorem weierstrass_l_series_bound_1 (h_loc_15089 : elliptic_series_condition_1) (hDiv : is_dedekind_bound)
    (h_arg_10951 : weierstrass_l_series_bound) : curve_lseries_bound_1 :=
  h_arg_10951 h_loc_15089 hDiv

theorem main_arithmetic_implication (h_loc_15089 : elliptic_series_condition_1) (h_arg_5368 : continuous_chart_condition) (h_loc_6431 : continuous_derivative_condition_2)
    (h_arg_11794 : upper_half_plane_mass_slash_equivariance) (h_arg_3572 : elliptic_uniformization_condition) (h_arg_4869 : number_field_ideal_condition_12) (hInv : elliptic_l_series_bound)
    (h_arg_1949 : weierstrass_l_series_hypothesis) (h_arg_8993 : weierstrass_l_series_principle) (hDiv : is_dedekind_bound)
    (h_arg_10951 : weierstrass_l_series_bound) (h_loc_2867 : curve_lseries_hypothesis) : elliptic_l_series_condition :=
  h_loc_2867 (l_series_of_invariance h_loc_15089 h_arg_5368 h_loc_6431 h_arg_11794 h_arg_3572 h_arg_4869 hInv h_arg_1949) h_arg_8993
    (weierstrass_l_series_bound_1 h_loc_15089 hDiv h_arg_10951)

theorem prime_condition_of_period (h_loc_15089 : elliptic_series_condition_1) (h_arg_9320 : weierstrass_period_condition_1)
    (h_loc_3734 : curve_lseries_bound_condition) : weierstrass_lseries_condition :=
  h_loc_3734 h_loc_15089 h_arg_9320

theorem l_series_condition_of_polynomial (hMin : finite_place_order_hypothesis) (h_loc_23776 : weierstrass_polynomial_condition) (h_loc_18763 : curve_lseries_bound) :
    l_series_weierstrass_condition :=
  h_loc_18763 hMin h_loc_23776

theorem independence_of_lseries_condition (hMin : finite_place_order_hypothesis) (h_loc_23776 : weierstrass_polynomial_condition)
    (h_loc_18763 : curve_lseries_bound) (h_arg_2795 : elliptic_curve_condition_1) (h_arg_9440 : uniform_nontorsion_height_lower_bound)
    (h_arg_12672 : elliptic_l_series_condition_1) (h_loc_1609 : curve_l_series_condition) : weierstrass_l_series_condition_2 :=
  h_loc_1609 (l_series_condition_of_polynomial hMin h_loc_23776 h_loc_18763) h_arg_2795 h_arg_9440 h_arg_12672

theorem weierstrass_analytic_reduction (h_mem_2554 : weierstrass_analytic_condition) (h_arg_7081 : admissible_weierstrass_coefficients)
    (h_arg_5855 : weierstrass_analytic_condition_1) (h_arg_10203 : weierstrass_analytic_condition_2) (h_arg_9889 : analytic_uniformization_condition_1) (h_loc_15089 : elliptic_series_condition_1)
    (h_arg_9320 : weierstrass_period_condition_1) (h_arg_14155 : curve_lseries_bound_condition) (h_loc_9444 : elliptic_l_series_condition_2)
    (h_arg_5368 : continuous_chart_condition) (h_loc_6431 : continuous_derivative_condition_2) (h_arg_11794 : upper_half_plane_mass_slash_equivariance) (h_arg_3572 : elliptic_uniformization_condition)
    (h_arg_4869 : number_field_ideal_condition_12) (hInv : elliptic_l_series_bound) (h_arg_1949 : weierstrass_l_series_hypothesis)
    (h_arg_8993 : weierstrass_l_series_principle) (hDiv : is_dedekind_bound) (h_arg_10951 : weierstrass_l_series_bound)
    (h_loc_2867 : curve_lseries_hypothesis) (h_arg_9557 : sharp_szpiro_conjecture_5) (h_loc_20711 : curve_lseries_estimate) :
    weierstrass_l_series_condition :=
  h_loc_20711 h_mem_2554 h_arg_7081 h_arg_5855 h_arg_10203 h_arg_9889 (prime_condition_of_period h_loc_15089 h_arg_9320 h_arg_14155) h_loc_9444
    (main_arithmetic_implication h_loc_15089 h_arg_5368 h_loc_6431 h_arg_11794 h_arg_3572 h_arg_4869 hInv h_arg_1949 h_arg_8993 hDiv h_arg_10951 h_loc_2867) h_arg_9557

theorem curve_analytic_arithmetic_reduction (h_mem_2554 : weierstrass_analytic_condition) (h_arg_7081 : admissible_weierstrass_coefficients)
    (h_arg_10203 : weierstrass_analytic_condition_2) (h_loc_15089 : elliptic_series_condition_1) (h_arg_5368 : continuous_chart_condition) (h_loc_6431 : continuous_derivative_condition_2)
    (h_arg_11794 : upper_half_plane_mass_slash_equivariance) (h_arg_3572 : elliptic_uniformization_condition) (h_arg_4869 : number_field_ideal_condition_12) (hInv : elliptic_l_series_bound)
    (h_arg_1949 : weierstrass_l_series_hypothesis) (h_arg_8993 : weierstrass_l_series_principle) (hDiv : is_dedekind_bound)
    (h_arg_10951 : weierstrass_l_series_bound) (h_loc_2867 : curve_lseries_hypothesis) (h_arg_9557 : sharp_szpiro_conjecture_5)
    (hMin : finite_place_order_hypothesis) (h_loc_23776 : weierstrass_polynomial_condition) (h_loc_18763 : curve_lseries_bound)
    (h_loc_21809 : uniform_weierstrass_torsion_card_bound) (h_arg_2795 : elliptic_curve_condition_1) (h_arg_9440 : uniform_nontorsion_height_lower_bound)
    (h_arg_12672 : elliptic_l_series_condition_1) (h_loc_1609 : curve_l_series_condition) (h_arg_12815 : curve_lseries_analytic_condition) : elliptic_l_series_bound_1 :=
  h_arg_12815 h_mem_2554 h_arg_7081 h_arg_10203
    (main_arithmetic_implication h_loc_15089 h_arg_5368 h_loc_6431 h_arg_11794 h_arg_3572 h_arg_4869 hInv h_arg_1949 h_arg_8993 hDiv h_arg_10951 h_loc_2867) h_arg_9557
    (l_series_condition_of_polynomial hMin h_loc_23776 h_loc_18763) h_loc_21809
    (independence_of_lseries_condition hMin h_loc_23776 h_loc_18763 h_arg_2795 h_arg_9440 h_arg_12672 h_loc_1609)

theorem analytic_reduction_of_l_series (h_mem_2554 : weierstrass_analytic_condition) (h_arg_7081 : admissible_weierstrass_coefficients)
    (h_arg_10203 : weierstrass_analytic_condition_2) (h_loc_15089 : elliptic_series_condition_1) (h_arg_5368 : continuous_chart_condition) (h_loc_6431 : continuous_derivative_condition_2)
    (h_arg_11794 : upper_half_plane_mass_slash_equivariance) (h_arg_3572 : elliptic_uniformization_condition) (h_arg_4869 : number_field_ideal_condition_12) (hInv : elliptic_l_series_bound)
    (h_arg_1949 : weierstrass_l_series_hypothesis) (h_arg_8993 : weierstrass_l_series_principle) (hDiv : is_dedekind_bound)
    (h_arg_10951 : weierstrass_l_series_bound) (h_loc_2867 : curve_lseries_hypothesis) (h_arg_9557 : sharp_szpiro_conjecture_5)
    (hMin : finite_place_order_hypothesis) (h_loc_23776 : weierstrass_polynomial_condition) (h_loc_18763 : curve_lseries_bound)
    (h_loc_21809 : uniform_weierstrass_torsion_card_bound) (h_arg_2795 : elliptic_curve_condition_1) (h_arg_9440 : uniform_nontorsion_height_lower_bound)
    (h_arg_12672 : elliptic_l_series_condition_1) (h_loc_1609 : curve_l_series_condition) (h_arg_12815 : curve_lseries_analytic_condition)
    (h_arg_1374 : two_cubic_hypothesis) (h_loc_8050 : curve_lseries_convergence) : curve_lseries_coefficient_condition :=
  h_loc_8050
    (curve_analytic_arithmetic_reduction h_mem_2554 h_arg_7081 h_arg_10203 h_loc_15089 h_arg_5368 h_loc_6431 h_arg_11794 h_arg_3572 h_arg_4869 hInv h_arg_1949 h_arg_8993 hDiv
      h_arg_10951 h_loc_2867 h_arg_9557 hMin h_loc_23776 h_loc_18763 h_loc_21809 h_arg_2795 h_arg_9440 h_arg_12672 h_loc_1609 h_arg_12815)
    h_arg_1374 (l_series_condition_of_polynomial hMin h_loc_23776 h_loc_18763) h_arg_2795 h_arg_9440 h_arg_12672

theorem weierstrass_analytic_consequence (h_mem_2554 : weierstrass_analytic_condition) (h_arg_7081 : admissible_weierstrass_coefficients)
    (h_arg_5855 : weierstrass_analytic_condition_1) (h_arg_10203 : weierstrass_analytic_condition_2) (h_arg_9889 : analytic_uniformization_condition_1) (h_loc_15089 : elliptic_series_condition_1)
    (h_arg_9320 : weierstrass_period_condition_1) (h_arg_14155 : curve_lseries_bound_condition) (h_loc_9444 : elliptic_l_series_condition_2)
    (h_arg_5368 : continuous_chart_condition) (h_loc_6431 : continuous_derivative_condition_2) (h_arg_11794 : upper_half_plane_mass_slash_equivariance) (h_arg_3572 : elliptic_uniformization_condition)
    (h_arg_4869 : number_field_ideal_condition_12) (hInv : elliptic_l_series_bound) (h_arg_1949 : weierstrass_l_series_hypothesis)
    (h_arg_8993 : weierstrass_l_series_principle) (hDiv : is_dedekind_bound) (h_arg_10951 : weierstrass_l_series_bound)
    (h_loc_2867 : curve_lseries_hypothesis) (h_loc_20711 : curve_lseries_estimate) (hMin : finite_place_order_hypothesis)
    (h_loc_23776 : weierstrass_polynomial_condition) (h_loc_18763 : curve_lseries_bound) (h_arg_2795 : elliptic_curve_condition_1) (h_arg_12672 : elliptic_l_series_condition_1)
    (h_loc_1609 : curve_l_series_condition) (h_arg_12815 : curve_lseries_analytic_condition) (h_arg_1374 : two_cubic_hypothesis)
    (h_loc_8050 : curve_lseries_convergence) (h_arg_9557 : SmoothHypersurfaceEstimates → sharp_szpiro_conjecture_5) (h_arg_9440 : SmoothHypersurfaceEstimates → uniform_nontorsion_height_lower_bound)
    (h_loc_21809 : SmoothHypersurfaceEstimates → uniform_weierstrass_torsion_card_bound) : curve_lseries_compatibility := fun habc ↦
  ⟨curve_analytic_arithmetic_reduction h_mem_2554 h_arg_7081 h_arg_10203 h_loc_15089 h_arg_5368 h_loc_6431 h_arg_11794 h_arg_3572 h_arg_4869 hInv h_arg_1949 h_arg_8993 hDiv
      h_arg_10951 h_loc_2867 (h_arg_9557 habc) hMin h_loc_23776 h_loc_18763 (h_loc_21809 habc) h_arg_2795 (h_arg_9440 habc) h_arg_12672 h_loc_1609 h_arg_12815,
    weierstrass_analytic_reduction h_mem_2554 h_arg_7081 h_arg_5855 h_arg_10203 h_arg_9889 h_loc_15089 h_arg_9320 h_arg_14155 h_loc_9444 h_arg_5368 h_loc_6431
      h_arg_11794 h_arg_3572 h_arg_4869 hInv h_arg_1949 h_arg_8993 hDiv h_arg_10951 h_loc_2867 (h_arg_9557 habc) h_loc_20711,
    analytic_reduction_of_l_series h_mem_2554 h_arg_7081 h_arg_10203 h_loc_15089 h_arg_5368 h_loc_6431 h_arg_11794 h_arg_3572 h_arg_4869 hInv h_arg_1949 h_arg_8993
      hDiv h_arg_10951 h_loc_2867 (h_arg_9557 habc) hMin h_loc_23776 h_loc_18763 (h_loc_21809 habc) h_arg_2795 (h_arg_9440 habc) h_arg_12672 h_loc_1609 h_arg_12815
      h_arg_1374 h_loc_8050,
    independence_of_lseries_condition hMin h_loc_23776 h_loc_18763 h_arg_2795 (h_arg_9440 habc) h_arg_12672 h_loc_1609⟩

theorem weierstrass_estimate_of_analytic_conditions (h_mem_2554 : weierstrass_analytic_condition) (h_arg_7081 : admissible_weierstrass_coefficients)
    (h_loc_15089 : elliptic_series_condition_1) (h_arg_5368 : continuous_chart_condition) (h_loc_6431 : continuous_derivative_condition_2) (h_arg_11794 : upper_half_plane_mass_slash_equivariance)
    (h_arg_3572 : elliptic_uniformization_condition) (h_arg_4869 : number_field_ideal_condition_12) (hInv : elliptic_l_series_bound)
    (h_arg_1949 : weierstrass_l_series_hypothesis) (h_arg_8993 : weierstrass_l_series_principle) (hDiv : is_dedekind_bound)
    (h_arg_10951 : weierstrass_l_series_bound) (h_loc_2867 : curve_lseries_hypothesis) (h_arg_1374 : two_cubic_hypothesis)
    (h_arg_13038 : sharp_szpiro_conjecture) (h_loc_7044 : weierstrass_independence_condition_3) : curve_linear_independence_bound :=
  h_loc_7044 h_mem_2554 h_arg_7081
    (main_arithmetic_implication h_loc_15089 h_arg_5368 h_loc_6431 h_arg_11794 h_arg_3572 h_arg_4869 hInv h_arg_1949 h_arg_8993 hDiv h_arg_10951 h_loc_2867) h_arg_1374
    h_arg_13038

theorem linear_independence_of_szpiro (hMin : finite_place_order_hypothesis) (h_loc_23776 : weierstrass_polynomial_condition)
    (h_loc_18763 : curve_lseries_bound) (h_arg_2795 : elliptic_curve_condition_1) (h_arg_9440 : uniform_nontorsion_height_lower_bound)
    (h_arg_12672 : elliptic_l_series_condition_1) (h_loc_8050 : weierstrass_linear_relation_condition) : curve_linear_independence_condition :=
  h_loc_8050 (l_series_condition_of_polynomial hMin h_loc_23776 h_loc_18763) h_arg_2795 h_arg_9440 h_arg_12672

end Corollaries_1
