module
public import P.PrimeTorsionCondition_M61903
public import P.WeierstrassPolynomialEstimate_M06297
public import P.WeierstrassPolynomialProperty_M68269
public import P.WeierstrassPolynomialConditionHolds_M05036
public import P.WeierstrassPolynomialSpec_M67055
public import P.CoeffEqZeroOfDvdSum_M70022
public import P.IsHomogeneousOfDegreeEq_M20516
public import P.MemIffCoeffDvd_M50900
public import P.RationalPrimeConditionsOfClear_M99268
public import P.PrimeLogGrowthConditionHolds_M77647
public import P.FieldValuationCriterion_M68699
public import P.ExistsSpecializationPreservingInvAndHe_M93296
public import P.FgAdjoinAndIsTranscendenceBasis_M69143
public import P.DvdConstantOfDvdInvariant_M31783
public import P.WeierstrassPolynomialCriterion_M15405
public import P.WeierstrassMvPolynomialCriterion_M30244
public import P.WeierstrassEstimate_M54984
public import P.WeierstrassLogEstimate_M84241
public import P.SzpiroConjecture_M15763

@[expose] public section

namespace Corollaries_1

theorem prime_conditions : finite_prime_weierstrass_polynomial_condition ∧ weierstrass_relation_condition ∧ weierstrass_height_condition :=
  prime_conditions_of_valuation field_valuation_criterion_2 weierstrass_valuation_criterion_1
    weierstrass_valuation_bound weierstrass_prime_valuation_criterion

theorem weierstrass_finite_of_prime_conditions (hA : prime_torsion_condition)
    (h_loc_17484 : uniform_weierstrass_estimate_criterion) : effective_weierstrass_bound :=
  h_loc_17484 weierstrass_polynomial_property_3.1 weierstrass_polynomial_condition_holds_1 weierstrass_polynomial_spec hA

theorem prime_finset_of_weierstrass (hA : prime_torsion_condition) (hU : prime_curve_bound_1)
    (hP : weierstrass_prime_bound_criterion) : weierstrass_prime_bound_condition elliptic_degree_bound_1 :=
  hP weierstrass_polynomial_property_3.1 weierstrass_polynomial_condition_holds_1 weierstrass_polynomial_spec (hU hA weierstrass_polynomial_spec)
    (prime_log_growth_condition_holds weierstrass_polynomial_spec) (weierstrass_model_of_polynomial_condition linear_independent_weierstrass_word_polynomials)
    prime_coordinate_estimate_3 prime_integer_estimate

theorem weierstrass_finiteness_of_prime_conditions (hA : prime_torsion_condition) (h_loc_17484 : uniform_weierstrass_estimate_criterion)
    (hU : prime_curve_bound_1) (hP : weierstrass_prime_bound_criterion) (hS : weierstrass_prime_bound_of_uniform_error)
    (hL : weierstrass_prime_hypothesis) (h_loc_10044 : torsion_prime_reduction_condition) (h_le_527 : weierstrass_prime_bound_reduction)
    (hE : weierstrass_prime_uniformity) : finite_weierstrass_condition_1 := fun K hK ↦
  hE K (hL K weierstrass_polynomial_property_3.2.1 (prime_finset_of_weierstrass hA hU hP)
      prime_conditions.2.1 prime_conditions.2.2 (hS K hK))
    (h_le_527 (weierstrass_finite_of_prime_conditions hA h_loc_17484) weierstrass_polynomial_property_3.2.1 h_loc_10044)

theorem weierstrass_finset_bound_of_prime_bounds (hA : prime_torsion_condition) (h_loc_17484 : uniform_weierstrass_estimate_criterion)
    (hU : prime_curve_bound_1) (hP : weierstrass_prime_bound_criterion) (hS : weierstrass_prime_bound_of_uniform_error)
    (hL : weierstrass_prime_hypothesis) (h_loc_10044 : torsion_prime_reduction_condition) (h_le_527 : weierstrass_prime_bound_reduction)
    (hE : weierstrass_prime_uniformity) (hD : weierstrass_prime_condition_17) : computable_weierstrass_estimate :=
  fun K hK ↦ hD _ (weierstrass_finiteness_of_prime_conditions hA h_loc_17484 hU hP hS hL h_loc_10044 h_le_527 hE K hK)

theorem weierstrass_finset_of_prime_conditions (hA : prime_torsion_condition) (h_loc_17484 : uniform_weierstrass_estimate_criterion)
    (hU : prime_curve_bound_1) (hP : weierstrass_prime_bound_criterion) (hS : weierstrass_prime_bound_of_uniform_error)
    (h_loc_10044 : torsion_prime_reduction_condition) (hT : elliptic_prime_condition_1)
    (hR : weierstrass_level_of_prime_threshold) : finite_weierstrass_condition := fun K hK ↦
  hR _ weierstrass_polynomial_criterion_1 weierstrass_mv_polynomial_criterion
    (hT K weierstrass_polynomial_property_3.2.2.2 (weierstrass_finite_of_prime_conditions hA h_loc_17484)
      (prime_finset_of_weierstrass hA hU hP) prime_conditions.1 prime_conditions.2.1
      prime_conditions.2.2 (hS K hK) h_loc_10044)

theorem weierstrass_effectivity_of_prime_conditions (hA : prime_torsion_condition) (h_loc_17484 : uniform_weierstrass_estimate_criterion)
    (hU : prime_curve_bound_1) (hP : weierstrass_prime_bound_criterion) (hS : weierstrass_prime_bound_of_uniform_error)
    (h_loc_10044 : torsion_prime_reduction_condition) (hT : elliptic_prime_condition_1)
    (hR : weierstrass_level_of_prime_threshold) (hC : weierstrass_level_transfer) :
    weierstrass_effectivity := fun K hK ↦
  hC _ weierstrass_polynomial_condition_holds_1 (weierstrass_finset_of_prime_conditions hA h_loc_17484 hU hP hS h_loc_10044 hT hR K hK)

theorem weierstrass_prime_conditions_combined (hA : prime_torsion_condition) (h_loc_17484 : uniform_weierstrass_estimate_criterion)
    (hU : prime_curve_bound_1) (hP : weierstrass_prime_bound_criterion) (hS : weierstrass_prime_bound_of_uniform_error)
    (hL : weierstrass_prime_hypothesis) (h_loc_10044 : torsion_prime_reduction_condition) (h_le_527 : weierstrass_prime_bound_reduction)
    (hE : weierstrass_prime_uniformity) (hT : elliptic_prime_condition_1)
    (hR : weierstrass_level_of_prime_threshold) (hC : weierstrass_level_transfer)
    (hI : weierstrass_reduction_condition_17) : weierstrass_finite_search := fun K c hK hc ↦
  hI c (weierstrass_search_bound K) (elliptic_height_bound K) hc
    (weierstrass_finiteness_of_prime_conditions hA h_loc_17484 hU hP hS hL h_loc_10044 h_le_527 hE K hK)
    (weierstrass_finite_of_prime_conditions hA h_loc_17484) weierstrass_polynomial_property_3.2.2.1 weierstrass_polynomial_property_3.2.1
    (weierstrass_effectivity_of_prime_conditions hA h_loc_17484 hU hP hS h_loc_10044 hT hR hC K hK)

theorem weierstrass_finset_bound_of_log_estimates (hA : prime_torsion_condition) (h_loc_17484 : uniform_weierstrass_estimate_criterion)
    (hU : prime_curve_bound_1) (hP : weierstrass_prime_bound_criterion) (hS : weierstrass_prime_bound_of_uniform_error)
    (hL : weierstrass_prime_hypothesis) (h_loc_10044 : torsion_prime_reduction_condition) (h_le_527 : weierstrass_prime_bound_reduction)
    (hE : weierstrass_prime_uniformity) (hSM : weierstrass_local_condition_15)
    (hMin : weierstrass_prime_bound_8) : weierstrass_search_condition := fun K hK ↦
  hMin _ (weierstrass_finiteness_of_prime_conditions hA h_loc_17484 hU hP hS hL h_loc_10044 h_le_527 hE K hK)
    (hSM szpiro_conjecture weierstrass_estimate_1) weierstrass_polynomial_property_3
    weierstrass_log_estimate_2

end Corollaries_1
