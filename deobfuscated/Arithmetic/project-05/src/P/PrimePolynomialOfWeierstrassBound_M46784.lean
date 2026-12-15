module
public import P.PrimeDegreeCutoff_M24121
public import P.WeierstrassFinitenessOfPrimeConditions_M07234
public import P.RationalPrimePolynomialBound_M40252
public import P.XDenominatorZero_M88307
public import P.WeierstrassPrimeDenominatorCriterion_M37127
public import P.SumInvSqIccLe_M17160

@[expose] public section

namespace Corollaries_1

theorem prime_polynomial_of_weierstrass_bound (hA : prime_torsion_condition) (h_loc_17484 : uniform_weierstrass_estimate_criterion)
    (hU : prime_curve_bound_1) (hP : weierstrass_prime_bound_criterion) (hS : weierstrass_prime_bound_of_uniform_error)
    (hL : weierstrass_prime_hypothesis) (h_loc_10044 : torsion_prime_reduction_condition) (h_le_527 : weierstrass_prime_bound_reduction)
    (hE : weierstrass_prime_uniformity)
    (hI : prime_polynomial_growth_condition) : prime_polynomial_bound_3 := fun K c hK hc ↦
  hI c (weierstrass_search_bound K) weierstrass_polynomial_property_3 (weierstrass_finite_of_prime_conditions hA h_loc_17484)
    (weierstrass_finiteness_of_prime_conditions hA h_loc_17484 hU hP hS hL h_loc_10044 h_le_527 hE K hK) hc

theorem prime_polynomial_of_reduction (hA : prime_torsion_condition) (h_loc_17484 : uniform_weierstrass_estimate_criterion)
    (hU : prime_curve_bound_1) (hP : weierstrass_prime_bound_criterion) (hS : weierstrass_prime_bound_of_uniform_error)
    (hL : weierstrass_prime_hypothesis) (h_loc_10044 : torsion_prime_reduction_condition) (h_le_527 : weierstrass_prime_bound_reduction)
    (hE : weierstrass_prime_uniformity)
    (hR : prime_polynomial_density_condition) (hI : prime_polynomial_divisibility_condition) :
    prime_polynomial_condition_33 := fun K c hK hc ↦
  hI c (weierstrass_search_bound K) weierstrass_polynomial_property_3 (weierstrass_finite_of_prime_conditions hA h_loc_17484) (hR c hc)
    (weierstrass_finiteness_of_prime_conditions hA h_loc_17484 hU hP hS hL h_loc_10044 h_le_527 hE K hK)

theorem prime_polynomial_of_integrality (hA : prime_torsion_condition) (h_loc_17484 : uniform_weierstrass_estimate_criterion)
    (hU : prime_curve_bound_1) (hP : weierstrass_prime_bound_criterion) (hS : weierstrass_prime_bound_of_uniform_error)
    (hL : weierstrass_prime_hypothesis) (h_loc_10044 : torsion_prime_reduction_condition) (h_le_527 : weierstrass_prime_bound_reduction)
    (hE : weierstrass_prime_uniformity)
    (hR : prime_polynomial_size_condition) (hI : uniform_prime_polynomial_bound_1) :
    prime_polynomial_criterion_6 := fun K E hK hM ↦
  hI (weierstrass_search_bound K) E weierstrass_polynomial_property_3 (weierstrass_finite_of_prime_conditions hA h_loc_17484)
    (hR E rational_prime_polynomial_bound hM)
    (weierstrass_prime_polynomial_condition_1 weierstrass_prime_denominator_criterion rational_prime_polynomial_bound) logarithmic_finset_estimate
    (weierstrass_finiteness_of_prime_conditions hA h_loc_17484 hU hP hS hL h_loc_10044 h_le_527 hE K hK)

end Corollaries_1
