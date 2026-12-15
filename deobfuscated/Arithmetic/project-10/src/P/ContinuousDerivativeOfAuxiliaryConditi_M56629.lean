module
public import P.ExistsAnnihilatorModPrincipal_M62182
public import P.ModularMatrix_M26446

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

theorem strip_sampling_of_dedekind_bound (h_arg_14630 : continuous_chart_condition) (hDiv : is_dedekind_bound)
    (h_arg_4340 : derivative_continuity_compatibility) : analytic_strip_sampling_bound :=
  h_arg_4340 h_arg_14630 hDiv

theorem continuous_derivative_of_auxiliary_conditions (h_arg_14630 : continuous_chart_condition) (h_arg_11794 : upper_half_plane_mass_slash_equivariance) (h_loc_6431 : continuous_derivative_of_chart_conditions) :
    continuous_derivative_condition_2 :=
  h_loc_6431 h_arg_14630 h_arg_11794

theorem group_condition_of_polynomial_bounds (h_arg_11794 : upper_half_plane_mass_slash_equivariance) (h_loc_21157 : number_field_polynomial_bound_1) (h_arg_11905 : continuous_derivative_bound_2)
    (h_loc_18119 : field_approximation_error_of_effective_vojta) : cusp_form_mass_sum_bound :=
  h_loc_18119 h_loc_21157 (h_arg_11905 h_arg_11794)

theorem weierstrass_analytic_of_dedekind_bound (h_arg_11794 : upper_half_plane_mass_slash_equivariance) (h_arg_14630 : continuous_chart_condition) (hDiv : is_dedekind_bound)
    (h_arg_4340 : derivative_continuity_compatibility) (h_loc_6431 : continuous_derivative_of_chart_conditions) (h_loc_21157 : number_field_polynomial_bound_1) (h_arg_11905 : continuous_derivative_bound_2)
    (h_loc_18119 : field_approximation_error_of_effective_vojta) (h_arg_3572 : continuous_derivative_condition_23) : elliptic_uniformization_condition :=
  h_arg_3572 (strip_sampling_of_dedekind_bound h_arg_14630 hDiv h_arg_4340) (continuous_derivative_of_auxiliary_conditions h_arg_14630 h_arg_11794 h_loc_6431)
    (group_condition_of_polynomial_bounds h_arg_11794 h_loc_21157 h_arg_11905 h_loc_18119) hDiv

theorem weierstrass_condition_of_measure (h_arg_9320 : weierstrass_period_condition_1) (h_arg_11794 : upper_half_plane_mass_slash_equivariance)
    (h_arg_14630 : continuous_chart_condition) (h_loc_6431 : continuous_derivative_of_chart_conditions) (h_arg_7265 : derivative_continuity_hypothesis) (h_arg_4890 : derivative_continuity_condition_5)
    (h_loc_13026 : complex_derivative_area_formula) (h_arg_6585 : lattice_periodization_integral_bounds) (h_arg_9714 : derivative_continuity_estimate) :
    analytic_weierstrass_condition_1 :=
  h_arg_9714 h_arg_9320 (h_arg_7265 h_arg_9320) (h_arg_4890 h_arg_9320) h_loc_13026 h_arg_6585 (continuous_derivative_of_auxiliary_conditions h_arg_14630 h_arg_11794 h_loc_6431)

theorem weierstrass_analytic_of_periods (h_arg_9320 : weierstrass_period_condition_1) (h_arg_11794 : upper_half_plane_mass_slash_equivariance)
    (h_arg_14630 : continuous_chart_condition) (h_loc_6431 : continuous_derivative_of_chart_conditions) (h_arg_7265 : derivative_continuity_hypothesis) (h_arg_4890 : derivative_continuity_condition_5)
    (h_loc_13026 : complex_derivative_area_formula) (h_arg_6585 : lattice_periodization_integral_bounds) (h_arg_9714 : derivative_continuity_estimate)
    (h_arg_13254 : differential_continuity_condition_17) : weierstrass_analytic_estimate :=
  h_arg_13254 h_arg_9320 h_loc_13026 h_arg_6585 (continuous_derivative_of_auxiliary_conditions h_arg_14630 h_arg_11794 h_loc_6431)
    (weierstrass_condition_of_measure h_arg_9320 h_arg_11794 h_arg_14630 h_loc_6431 h_arg_7265 h_arg_4890 h_loc_13026 h_arg_6585 h_arg_9714)

theorem weierstrass_analytic_of_prime_bounds (h_arg_5855 : weierstrass_analytic_condition_1) (h_arg_1037 : slash_sum_invariance_condition)
    (h_loc_9444 : differentiable_family_condition_1) (h_loc_7730 : continuous_map_condition_2) (h_arg_10203 : differentiability_condition_12) :
    weierstrass_analytic_condition_2 :=
  h_arg_10203 h_arg_5855 (h_loc_9444 h_arg_1037) (h_loc_7730 h_arg_1037 (h_loc_9444 h_arg_1037))

theorem weierstrass_of_period_and_prime_bounds (h_arg_9320 : weierstrass_period_condition_1) (h_loc_1554 : gamma_zero_prime_power_coset_permutation) (h_arg_5855 : weierstrass_analytic_condition_1)
    (h_arg_13872 : continuous_family_condition) : curve_analytic_condition_1 :=
  h_arg_13872 h_arg_9320 h_loc_1554 h_arg_5855

theorem finite_condition_of_meromorphic_reduction (h_arg_13582 : meromorphic_weierstrass_condition) (h_arg_9963 : meromorphic_weierstrass_condition_3)
    (h_loc_6447 : countable_homogeneous_zero_sets) (h_arg_14082 : meromorphic_weierstrass_condition_2) (h_loc_13086 : modular_relation_vanishing)
    (h_arg_7862 : meromorphic_reduction_1) : elliptic_curve_condition :=
  h_arg_7862 h_arg_13582 h_arg_9963 h_loc_6447 h_arg_14082 h_loc_13086

theorem meromorphic_condition_of_reduction (h_arg_7862 : elliptic_curve_condition) (h_arg_10104 : meromorphic_reduction) :
    modular_transform_family_card_bound :=
  h_arg_10104 h_arg_7862

theorem meromorphic_of_stabilizer_and_order (h_loc_18205 : integral_q_expansion) (h_arg_13569 : level_slash_stabilizer_condition)
    (h_loc_21587 : weierstrass_order_condition_1) : elliptic_curve_bound :=
  h_loc_21587 h_loc_18205 h_arg_13569

theorem weierstrass_integrality_of_q_expansion (h_arg_7862 : elliptic_curve_condition) (h_arg_10104 : meromorphic_reduction)
    (h_loc_18205 : integral_q_expansion) (h_arg_13569 : level_slash_stabilizer_condition) (h_loc_21587 : weierstrass_order_condition_1)
    (h_le_5208 : gamma_one_coset_lower_bound) (h_loc_11817 : weierstrass_pole_condition_3) (h_arg_10375 : weierstrass_integral_q_expansion) (h_arg_9320 : weierstrass_period_condition_1)
    (h_arg_3654 : weierstrass_pole_condition_2) : curve_meromorphic_condition :=
  h_arg_3654 (meromorphic_condition_of_reduction h_arg_7862 h_arg_10104) (meromorphic_of_stabilizer_and_order h_loc_18205 h_arg_13569 h_loc_21587)
    h_le_5208 h_loc_11817 h_arg_10375 h_arg_9320

theorem weierstrass_integral_of_meromorphic (h_arg_3654 : curve_meromorphic_condition) (h_arg_13872 : curve_analytic_condition_1)
    (h_arg_9320 : weierstrass_period_condition_1) (h_arg_9889 : weierstrass_meromorphicity_2) : analytic_uniformization_condition_1 :=
  h_arg_9889 h_arg_3654 h_arg_13872 h_arg_9320

theorem weierstrass_condition_of_analyticity (h_mem_2554 : weierstrass_analytic_condition) (h_arg_7081 : admissible_weierstrass_coefficients)
    (h_arg_10203 : weierstrass_analytic_condition_2) (h_arg_9889 : analytic_uniformization_condition_1) (h_arg_9714 : analytic_weierstrass_condition_1)
    (h_arg_3572 : elliptic_uniformization_condition) (h_loc_13026 : sharp_szpiro_condition_1) (h_loc_796 : szpiro_growth_property)
    (h_arg_1327 : weierstrass_analyticity_1) : curve_analytic_condition :=
  h_arg_1327 h_mem_2554 h_arg_7081 h_arg_10203 h_arg_9889 h_arg_9714 h_arg_3572 h_loc_13026 h_loc_796

theorem weierstrass_analytic_of_local_estimates (h_mem_2554 : weierstrass_analytic_condition) (h_arg_7081 : admissible_weierstrass_coefficients)
    (h_arg_10203 : weierstrass_analytic_condition_2) (h_arg_9889 : analytic_uniformization_condition_1) (h_arg_9714 : analytic_weierstrass_condition_1)
    (h_arg_3572 : elliptic_uniformization_condition) (h_loc_13026 : sharp_szpiro_condition_1) (h_loc_796 : szpiro_growth_of_hypersurface_estimates)
    (h_arg_1327 : weierstrass_analyticity_1) : weierstrass_analytic_compatibility :=
  fun habc ↦
    weierstrass_condition_of_analyticity h_mem_2554 h_arg_7081 h_arg_10203 h_arg_9889 h_arg_9714 h_arg_3572 h_loc_13026 (h_loc_796 habc) h_arg_1327

end Corollaries_1
