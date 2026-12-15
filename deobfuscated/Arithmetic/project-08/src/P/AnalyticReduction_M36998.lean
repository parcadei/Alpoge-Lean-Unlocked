module
public import P.DerivativeSuccPowMul_M46286
public import P.CoeffTaylorSeries_M02309
public import P.AnalyticAtMvPolynomialEval_M24084
public import P.AnalyticFixedPointRelation_M07475
public import P.ExistsSimpleZeroMobius_M59147

namespace Corollaries_1

public theorem analytic_multivariate_property : analytic_polynomial_condition_123 :=
  fun _ hj _ _ _ hu h₁ h₂ ↦ matrix_orbit_unique hj hu h₁ h₂

public theorem analytic_reduction : analytic_polynomial_condition_9 :=
  fun _ _ _ hψ h0 h1 h_loc_22933 ↦ orbit_condition_of_local_vanishing hψ h0 h1 h_loc_22933

public theorem analytic_polynomial_property_4 : analytic_polynomial_estimate_8 :=
  fun _ _ _ hψ h ↦ eventually_eval_zero_of_series_eq_zero hψ h

public theorem multivariate_polynomial_property_9 : analytic_polynomial_bound_19 :=
  fun _ _ _ _ _ _ _ hp dif_105 hA h_loc_6163 h ↦ modular_relation_of_local_vanishing hp dif_105 hA h_loc_6163 h

public theorem analytic_condition_holds : analytic_polynomial_relation_3 :=
  fun _ _ _ _ _ _ he hζ hg hg0 hg1 hR hlo_118 hM first_period_eq h_loc_23712 h_loc_6413 ↦
    analytic_fixed_point_relation he hζ hg hg0 hg1 hR hlo_118 hM first_period_eq h_loc_23712 h_loc_6413

public theorem analytic_prime_property : analytic_polynomial_criterion_2 :=
  fun _ _ _ hp hu ↦ exists_simple_zero_mobius hp hu

end Corollaries_1
