module
public import P.WeierstrassFinitenessOfPrimeConditions_M07234
public import P.NumberFieldDegreeHypothesisHolds_M18111
public import P.AbsMonomialLe_M92065
public import P.PrimeReductionConditionHolds_M60704
public import P.LinearFormsDeterminantBound_M47629
public import P.ExistsPrimitivePolynomialPresentation_M30043
public import P.SumLogPrimeFactorsLe_M49257
public import P.FactorialPowLeExp_M39624
public import P.WeierstrassFinsetCriterion_M45594
public import P.WeierstrassPrimeCriterionHolds_M19409
public import P.LogarithmicPrimeEstimate_M94675
public import P.WeierstrassPrimeThresholdOfReduction_M80969
public import P.EllipticPrimeBound_M82423
public import P.DuplicationDenominatorDegreeAndCoeff_M95448
public import P.WeierstrassHeightPos_M73411
public import P.WeierstrassPrimeEstimate_M59528
public import P.PrimeLogEstimate_M66985
public import P.ExistsAffinePointTransform_M44062
public import P.PrimrecPow_M72202
public import P.RealFinsetEstimate_M22869

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

theorem weierstrass_finite_set_bound_1 : effective_weierstrass_bound :=
  weierstrass_finite_of_prime_conditions prime_curve_estimate_1 prime_reduction_condition_holds

theorem weierstrass_finite_set_bound : finite_weierstrass_condition_1 :=
  weierstrass_finiteness_of_prime_conditions prime_curve_estimate_1 prime_reduction_condition_holds
    weierstrass_absolute_value_estimate_3 local_curve_condition_holds_1 weierstrass_support_estimate
    weierstrass_prime_spec weierstrass_finset_criterion weierstrass_prime_criterion_holds
    logarithmic_prime_estimate

theorem weierstrass_finite_set_estimate : computable_weierstrass_estimate :=
  fun K hK ↦ weierstrass_prime_estimate_1 _ (weierstrass_finite_set_bound K hK)

theorem weierstrass_finite_bound_1 : finite_weierstrass_condition :=
  weierstrass_finset_of_prime_conditions prime_curve_estimate_1 prime_reduction_condition_holds
    weierstrass_absolute_value_estimate_3 local_curve_condition_holds_1 weierstrass_support_estimate
    weierstrass_finset_criterion weierstrass_prime_threshold_of_reduction elliptic_prime_bound

theorem weierstrass_effectivity_1 : weierstrass_effectivity :=
  fun K hK ↦ weierstrass_prime_condition_holds_1 _ weierstrass_polynomial_condition_holds_1 (weierstrass_finite_bound_1 K hK)

theorem weierstrass_finite_set_criterion : weierstrass_finite_search := fun K c hK hc ↦
  weierstrass_modular_criterion c (weierstrass_search_bound K) (elliptic_height_bound K) hc (weierstrass_finite_set_bound K hK)
    weierstrass_finite_set_bound_1 weierstrass_polynomial_property_3.2.2.1 weierstrass_polynomial_property_3.2.1
    (weierstrass_effectivity_1 K hK)

theorem weierstrass_finite_set_condition : weierstrass_search_condition := fun K hK ↦
  weierstrass_log_estimate_1 _ (weierstrass_finite_set_bound K hK)
    (prime_log_estimate_7 szpiro_conjecture weierstrass_estimate_1)
    weierstrass_polynomial_property_3 weierstrass_log_estimate_2

theorem weierstrass_scale_of_natural_inequality (K : ℕ → ℕ) (hK : ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) :
    weierstrass_constant_condition (weierstrass_scale (sequence_threshold K 1)) :=
  weierstrass_finite_set_bound _ (real_finset_estimate _ (number_field_degree_hypothesis_holds K hK))

theorem log_bound_of_natural_inequality (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) :
    real_curve_bound (weierstrass_finite_bound (sequence_threshold K 1)) :=
  weierstrass_finite_set_estimate _ (real_finset_estimate _ (number_field_degree_hypothesis_holds K hK))

theorem weierstrass_bound_of_natural_inequality_1 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) :
    weierstrass_level_condition (elliptic_complexity_bound (sequence_threshold K 1)) :=
  weierstrass_finite_bound_1 _ (real_finset_estimate _ (number_field_degree_hypothesis_holds K hK))

theorem finset_bound_of_natural_inequality (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) :
    weierstrass_level_condition_1 (elliptic_height_bound (sequence_threshold K 1)) :=
  weierstrass_effectivity_1 _ (real_finset_estimate _ (number_field_degree_hypothesis_holds K hK))

theorem modular_bound_of_natural_inequality (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : polynomial_bound_at_constant c) :
    effective_curve_bound (curve_height_cutoff (sequence_threshold K 1) c) :=
  weierstrass_finite_set_criterion _ c (real_finset_estimate _ (number_field_degree_hypothesis_holds K hK)) hc

theorem weierstrass_log_bound_of_natural_inequality (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) :
    curve_growth_condition (weierstrass_count_constant (sequence_threshold K 1)) :=
  weierstrass_finite_set_condition _ (real_finset_estimate _ (number_field_degree_hypothesis_holds K hK))

end Corollaries_1
