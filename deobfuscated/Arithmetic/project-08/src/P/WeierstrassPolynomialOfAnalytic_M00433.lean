module
public import P.TaylorSeriesConstantCoeff_M41039
public import P.AnalyticAuxiliaryEstimate_M88069
public import P.AnalyticReduction_M36998
public import P.CardinalEqContinuumOverCountable_M80907
public import P.LaurentSeriesMapInjective_M90450
public import P.CommonDenominatorNonzero_M50572
public import P.ConstantCoeffAevalRatMvPolynomial_M04696
public import P.CoeffTaylorSeries_M95988
public import P.JInvariantSpecialParameter_M70004
public import P.ComplexContinuityCriterion_M76017
public import P.EllipticArithmeticCriterion_M42291
public import P.ShortCurveCFour_M24908
public import P.WeierstrassPlaceProperty_M49331
public import P.WeierstrassConditionHolds_M56077
public import P.SharpSzpiroConjectureHolds_M47446

@[expose] public section

namespace Corollaries_1

private theorem weierstrass_polynomial_of_analytic (hE : elliptic_analytic_condition)
    (hT : analytic_weierstrass_condition) (hC : laurent_multiple_x_taylor_realization)
    (hS : local_curve_point_with_prescribed_multiples) (hM : elliptic_period_condition_1) (hF : elliptic_uniformization_condition_1)
    (hB : elliptic_function_condition) :
    matrix_orbit_of_laurent_point_series :=
  hT hE (weierstrass_analytic_polynomial_bound hC hS hM hF hB analytic_auxiliary_estimate analytic_reduction)

private theorem weierstrass_polynomial_of_prime (hS : local_curve_point_with_prescribed_multiples)
    (hG : serre_uniformity_question_1) (hL : normalized_product_eq_torsion_value) : matrix_orbit_of_laurent_point_series :=
  weierstrass_polynomial_of_analytic polynomial_field_criterion_1
    weierstrass_polynomial_analyticity weierstrass_analytic_criterion hS
    (weierstrass_continuity_estimate hG elliptic_arithmetic_criterion hL complex_continuity_criterion)
    complex_analytic_criterion analytic_polynomial_criterion

theorem weierstrass_polynomial_criterion_3 : matrix_orbit_of_laurent_point_series :=
  weierstrass_polynomial_of_prime analytic_prime_estimate
    (weierstrass_condition_holds_1 sharp_szpiro_conjecture_holds_1)
    (weierstrass_place_property (serre_uniformity_bound_holds sharp_szpiro_conjecture_holds_1)
      elliptic_arithmetic_criterion)

end Corollaries_1
