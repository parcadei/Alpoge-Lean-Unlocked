module
public import P.WeierstrassFiniteSetBound_M07273
public import P.PrimePolynomialOfWeierstrassBound_M46784
public import P.PrimeFinsetImplication_M43108
public import P.IntermediateFieldConditionOfBounds_M75092
public import P.PrimePolynomialBoundOfAuxiliaryEstimat_M55174
public import P.WeierstrassHeightPos_M96731
public import P.RatAbsNormEqGenerator_M51522
public import P.NaiveHeightLeOfPrimeSupport_M67402
public import P.OneLeNaturalRadical_M52433
public import P.LeTwoMulOfSqLe_M70604
public import P.ComputableNatMul_M52115
public import P.PrimeCountingTheorem_M93077
public import P.NaturalExponentBound_M09264
public import P.LogFourLeTwo_M15756
public import P.ComputableFactorial_M99080
public import P.ArithmeticCriterion_M98195
public import P.CoreCondition_M70002
public import P.ExpNatLeThreePow_M87049
public import P.PrimrecNatPow_M09924
public import P.IntermediateNumberFieldCriterion_M29213
public import P.HeightMulLe_M07707
public import P.NumberFieldIntermediateFieldCondition_M08222
public import P.HeightOne_M28468
public import P.ComputableNatMul_M04703
public import P.PolynomialPrimeCountBound_M20870
public import P.PolynomialPrimeCondition_M90383

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

theorem polynomial_prime_lemma : prime_polynomial_bound_3 :=
  prime_polynomial_of_weierstrass_bound prime_curve_estimate_1 prime_reduction_condition_holds
    weierstrass_absolute_value_estimate_3 local_curve_condition_holds_1 weierstrass_support_estimate
    weierstrass_prime_spec weierstrass_finset_criterion weierstrass_prime_criterion_holds
    logarithmic_prime_estimate polynomial_prime_condition_11

theorem prime_polynomial_property_6 : prime_polynomial_condition_33 :=
  prime_polynomial_of_reduction prime_curve_estimate_1 prime_reduction_condition_holds
    weierstrass_absolute_value_estimate_3 local_curve_condition_holds_1 weierstrass_support_estimate
    weierstrass_prime_spec weierstrass_finset_criterion weierstrass_prime_criterion_holds
    logarithmic_prime_estimate
    prime_polynomial_reduction_condition weierstrass_prime_condition_16

theorem prime_polynomial_test_1 : prime_polynomial_criterion_6 :=
  prime_polynomial_of_integrality prime_curve_estimate_1 prime_reduction_condition_holds
    weierstrass_absolute_value_estimate_3 local_curve_condition_holds_1 weierstrass_support_estimate
    weierstrass_prime_spec weierstrass_finset_criterion weierstrass_prime_criterion_holds
    logarithmic_prime_estimate
    prime_polynomial_estimate weierstrass_prime_estimate_5

theorem polynomial_prime_bound_of_natural_inequality (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : polynomial_bound_at_constant c) :
    prime_threshold_condition (prime_degree_cutoff_1 (sequence_threshold K 1) c) :=
  polynomial_prime_lemma _ c (real_finset_estimate _ (number_field_degree_hypothesis_holds K hK)) hc

theorem logarithmic_bound_of_natural_inequality (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : local_dedekind_degree_growth_condition 1 3 {2} c) :
    polynomial_constant_condition (prime_coefficient_cutoff (sequence_threshold K 1) c) :=
  prime_polynomial_property_6 _ c (real_finset_estimate _ (number_field_degree_hypothesis_holds K hK)) hc

theorem prime_bound_of_natural_inequality_1 (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) (E : ℕ) (hE : cubic_radical_inequality E) :
    sieve_threshold_condition (prime_exponent_bound_1 (sequence_threshold K 1) E) :=
  prime_polynomial_test_1 _ E
    (real_finset_estimate _ (number_field_degree_hypothesis_holds K hK)) hE

theorem finite_prime_estimate_5 : computable_prime_family_condition :=
  prime_finset_implication prime_counting_theorem

theorem prime_finset_condition_holds_3 : effective_prime_set_bound :=
  prime_bound_of_natural_estimate prime_counting_theorem natural_exponent_bound

theorem prime_family_estimate_1 : prime_enumeration_condition :=
  prime_count_of_natural_bound prime_counting_theorem
    natural_bound_holds

theorem auxiliary_criterion_1 : uniform_bound_condition :=
  combined_bound_of_estimates arithmetic_criterion_1
    core_condition_26

theorem intermediate_field_condition_holds_2 : intermediate_field_condition_47 :=
  intermediate_field_condition_of_bounds number_field_integrality_theorem intermediate_number_field_criterion_2

theorem intermediate_field_criterion_holds : intermediate_field_criterion_1 :=
  intermediate_field_criterion_of_bounds number_field_integrality_theorem intermediate_number_field_criterion_2
    number_field_extension_criterion_9 number_field_intermediate_field_condition_2

theorem intermediate_number_field_condition_6 : number_field_extension_condition_4 :=
  intermediate_field_condition_of_bounds_1 number_field_integrality_theorem intermediate_number_field_criterion_2
    number_field_extension_criterion_9 intermediate_field_condition_68

theorem prime_polynomial_bound_2 : polynomial_prime_estimate_3 :=
  prime_polynomial_bound_of_auxiliary_estimates polynomial_prime_count_bound
    polynomial_prime_condition_10

end Corollaries_1
