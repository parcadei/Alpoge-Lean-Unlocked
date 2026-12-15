module
public import P.IsEtalePolynomialPresentation_M20256

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

theorem prime_condition_of_polynomial_conditions (h_arg_5368 : integral_curve_condition_1) (hSub : curve_polynomial_condition)
    (h_loc_8050 : endomorphism_combination_polynomial_spec) (h_loc_13674 : curve_reduction_condition) (h_loc_21843 : elliptic_polynomial_relation) : elliptic_polynomial_bound_1 :=
  h_loc_21843 h_arg_5368 hSub h_loc_8050 h_loc_13674

theorem prime_condition_of_polynomial (h_arg_5368 : integral_curve_condition_1) (hSub : curve_polynomial_condition)
    (h_loc_8050 : endomorphism_combination_polynomial_spec) (h_loc_13674 : curve_reduction_condition) (h_loc_21843 : elliptic_polynomial_relation) (h_loc_24408 : bad_reduction_trace_square_condition)
    (h_arg_5855 : weierstrass_polynomial_identity_1) : weierstrass_analytic_condition_1 :=
  h_arg_5855 (prime_condition_of_polynomial_conditions h_arg_5368 hSub h_loc_8050 h_loc_13674 h_loc_21843) h_loc_24408

theorem analytic_condition_of_prime (h_arg_5855 : weierstrass_analytic_condition_1) (h_arg_7081 : weierstrass_analytic_hypothesis) :
    admissible_weierstrass_coefficients :=
  h_arg_7081 h_arg_5855

theorem prime_condition_of_ring (h_arg_921 : weierstrass_series_unique_solution) (h_loc_9909 : elliptic_integrality_of_weierstrass_polynomial) : elliptic_polynomial_integrality :=
  h_loc_9909 h_arg_921

theorem weierstrass_prime_polynomial_criterion (h_arg_921 : weierstrass_series_unique_solution) (h_arg_13329 : exists_formal_weierstrass_point_relation)
    (hAdd : formal_curve_condition_neg_sub) (h_loc_4793 : unique_etale_presentation_and_transcendence) (h_loc_2605 : weierstrass_polynomial_estimate_3)
    (h_arg_5368 : integral_curve_condition_1) (hSub : curve_polynomial_condition) (h_loc_8050 : endomorphism_combination_polynomial_spec)
    (h_loc_13674 : curve_reduction_condition) (h_loc_21843 : elliptic_polynomial_relation) (h_loc_24408 : bad_reduction_trace_square_condition) (h_loc_9909 : elliptic_integrality_of_weierstrass_polynomial)
    (hType : curve_series_condition) : elliptic_polynomial_growth :=
  hType h_arg_13329 hAdd h_loc_4793 h_loc_2605 (prime_condition_of_polynomial_conditions h_arg_5368 hSub h_loc_8050 h_loc_13674 h_loc_21843) h_loc_24408
    (prime_condition_of_ring h_arg_921 h_loc_9909)

theorem weierstrass_polynomial_reduction (h_arg_921 : weierstrass_series_unique_solution) (h_arg_13329 : exists_formal_weierstrass_point_relation)
    (hAdd : formal_curve_condition_neg_sub) (h_loc_1905 : division_polynomial_condition) (h_loc_4793 : unique_etale_presentation_and_transcendence)
    (h_loc_2605 : weierstrass_polynomial_estimate_3) (h_arg_5368 : integral_curve_condition_1) (hSub : curve_polynomial_condition)
    (h_loc_8050 : endomorphism_combination_polynomial_spec) (h_loc_13674 : curve_reduction_condition) (h_loc_21843 : elliptic_polynomial_relation) (h_loc_24408 : bad_reduction_trace_square_condition)
    (h_loc_9909 : elliptic_integrality_of_weierstrass_polynomial) (hType : curve_series_condition) (h_arg_10375 : weierstrass_polynomial_bound_4) : curve_polynomial_identity_condition :=
  h_arg_10375 h_arg_921 h_loc_1905
    (weierstrass_prime_polynomial_criterion h_arg_921 h_arg_13329 hAdd h_loc_4793 h_loc_2605 h_arg_5368 hSub h_loc_8050 h_loc_13674 h_loc_21843 h_loc_24408 h_loc_9909
      hType)

theorem weierstrass_property_of_ring_identities (h_arg_921 : weierstrass_series_unique_solution) (h_arg_13329 : exists_formal_weierstrass_point_relation)
    (hAdd : formal_curve_condition_neg_sub) (h_loc_1905 : division_polynomial_condition) (h_loc_4793 : unique_etale_presentation_and_transcendence)
    (h_loc_2605 : weierstrass_polynomial_estimate_3) (h_arg_5368 : integral_curve_condition_1) (hSub : curve_polynomial_condition)
    (h_loc_8050 : endomorphism_combination_polynomial_spec) (h_loc_13674 : curve_reduction_condition) (h_loc_21843 : elliptic_polynomial_relation) (h_loc_24408 : bad_reduction_trace_square_condition)
    (h_arg_5855 : weierstrass_polynomial_identity_1) (h_loc_9909 : elliptic_integrality_of_weierstrass_polynomial) (hType : curve_series_condition) (h_arg_10375 : weierstrass_polynomial_bound_4)
    (h_mem_2554 : weierstrass_polynomial_compatibility) (h_arg_10365 : weierstrass_polynomial_condition_2) (h_arg_7081 : weierstrass_analytic_hypothesis)
    (h_loc_24229 : singular_curve_condition) : weierstrass_integral_q_expansion :=
  h_loc_24229
    (weierstrass_polynomial_reduction h_arg_921 h_arg_13329 hAdd h_loc_1905 h_loc_4793 h_loc_2605 h_arg_5368 hSub h_loc_8050 h_loc_13674 h_loc_21843 h_loc_24408 h_loc_9909
      hType h_arg_10375)
    h_mem_2554 h_arg_10365 h_loc_1905 h_arg_921
    (analytic_condition_of_prime (prime_condition_of_polynomial h_arg_5368 hSub h_loc_8050 h_loc_13674 h_loc_21843 h_loc_24408 h_arg_5855) h_arg_7081)

end Corollaries_1
