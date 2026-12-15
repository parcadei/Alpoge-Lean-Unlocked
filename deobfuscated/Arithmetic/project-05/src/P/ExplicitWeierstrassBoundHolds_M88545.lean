import P.EtaleSolutionOfDegreeStep_M15099
import P.SzpiroPairingConditionHolds_M86726
import P.SzpiroConjectureHolds_M72165
import P.PrimePolynomialDegreeBoundOfFieldEstim_M19069
import P.WeierstrassFinitenessOfPrimeConditions_M07234
import P.WeierstrassPrimeCriterionHolds_M19409
import P.PrimeReductionConditionHolds_M60704
import P.AbsMonomialLe_M92065
import P.ExistsPrimitivePolynomialPresentation_M30043
import P.LinearFormsDeterminantBound_M47629
import P.WeierstrassHeightPos_M73411
import P.PrimrecPow_M72202
import P.WeierstrassPrimeEstimate_M59528
import P.FactorialPowLeExp_M39624
import P.ExistsAffinePointTransform_M44062
import P.LogarithmicPrimeEstimate_M94675
import P.SumLogPrimeFactorsLe_M49257
import P.WeierstrassFinsetCriterion_M45594
import P.PrimeLogEstimate_M66985
import P.DuplicationDenominatorDegreeAndCoeff_M95448
import P.EllipticPrimeBound_M82423
import P.WeierstrassPrimeThresholdOfReduction_M80969

namespace w_arith.NatBounds.NaturalArithmetic_3

open AbcStatement_1 Corollaries_1

theorem specialized_weierstrass_inequality {K : ℕ} (hK : NaturalInequalityAt_1 (1 / (((49 : ℕ) : ℝ) + 1)) K) : szpiro_pair_power_inequality (1 / 50) K := by
  have bounded_field_representation_one : (1 : ℝ) ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · have := hK 1 1 2 one_pos one_pos (by simp) rfl
      norm_num at this
    · exact_mod_cast h
  rw [show (1 : ℝ) / (((49 : ℕ) : ℝ) + 1) = 1 / 50 by norm_num] at hK
  exact szpiro_conjecture_holds_1 _ _ (by norm_num) (by norm_num) bounded_field_representation_one (szpiro_pairing_condition_holds _ _ hK)

theorem explicit_weierstrass_bound_holds : szpiro_pair_power_inequality (1 / 50) (ExplicitConstantsForm_1.integerConstant_1 49) :=
  specialized_weierstrass_inequality (ExplicitConstantsForm_1.natural_inequality_at_reciprocal 49)

theorem explicit_weierstrass_prime_estimate :
    curve_prime_height_condition (1 / (weierstrass_threshold : ℝ)) (weierstrass_count_bound_1 (ExplicitConstantsForm_1.integerConstant_1 49)) :=
  weierstrass_prime_spec _ weierstrass_polynomial_property_3.2.1
    (prime_finset_of_weierstrass prime_curve_estimate_1 weierstrass_absolute_value_estimate_3 local_curve_condition_holds_1)
    prime_conditions.2.1 prime_conditions.2.2 (weierstrass_support_estimate _ explicit_weierstrass_bound_holds)

theorem explicit_weierstrass_scale_bound : weierstrass_constant_condition (weierstrass_scale (ExplicitConstantsForm_1.integerConstant_1 49)) :=
  weierstrass_finiteness_of_prime_conditions prime_curve_estimate_1 prime_reduction_condition_holds weierstrass_absolute_value_estimate_3
    local_curve_condition_holds_1 weierstrass_support_estimate weierstrass_prime_spec weierstrass_finset_criterion
    weierstrass_prime_criterion_holds logarithmic_prime_estimate _ explicit_weierstrass_bound_holds

theorem explicit_real_log_estimate : real_curve_bound (weierstrass_finite_bound (ExplicitConstantsForm_1.integerConstant_1 49)) :=
  weierstrass_prime_estimate_1 _ explicit_weierstrass_scale_bound

theorem explicit_weierstrass_log_estimate : curve_growth_condition (weierstrass_count_constant (ExplicitConstantsForm_1.integerConstant_1 49)) :=
  weierstrass_log_estimate_1 _ explicit_weierstrass_scale_bound
    (prime_log_estimate_7 szpiro_conjecture weierstrass_estimate_1) weierstrass_polynomial_property_3
    weierstrass_log_estimate_2

theorem explicit_weierstrass_finset_condition : weierstrass_level_condition (elliptic_complexity_bound (ExplicitConstantsForm_1.integerConstant_1 49)) :=
  weierstrass_finset_of_prime_conditions prime_curve_estimate_1 prime_reduction_condition_holds weierstrass_absolute_value_estimate_3
    local_curve_condition_holds_1 weierstrass_support_estimate weierstrass_finset_criterion
    weierstrass_prime_threshold_of_reduction elliptic_prime_bound _ explicit_weierstrass_bound_holds

theorem explicit_finite_set_estimate : weierstrass_level_condition_1 (elliptic_height_bound (ExplicitConstantsForm_1.integerConstant_1 49)) :=
  weierstrass_effectivity_of_prime_conditions prime_curve_estimate_1 prime_reduction_condition_holds weierstrass_absolute_value_estimate_3
    local_curve_condition_holds_1 weierstrass_support_estimate weierstrass_finset_criterion
    weierstrass_prime_threshold_of_reduction elliptic_prime_bound weierstrass_prime_condition_holds_1 _ explicit_weierstrass_bound_holds

theorem explicit_modular_finset_condition :
    effective_curve_bound (curve_height_cutoff (ExplicitConstantsForm_1.integerConstant_1 49) (IntegralModel.polynomial_global_bound ExplicitConstantsForm_1.degree_step_bound)) :=
  weierstrass_prime_conditions_combined prime_curve_estimate_1 prime_reduction_condition_holds weierstrass_absolute_value_estimate_3
    local_curve_condition_holds_1 weierstrass_support_estimate weierstrass_prime_spec weierstrass_finset_criterion
    weierstrass_prime_criterion_holds logarithmic_prime_estimate weierstrass_prime_threshold_of_reduction
    elliptic_prime_bound weierstrass_prime_condition_holds_1 weierstrass_modular_criterion _ _ explicit_weierstrass_bound_holds
    (IntegralModel.polynomial_bound_at_constant_of_field_estimate ExplicitConstantsForm_1.etale_solution_of_degree_step)

end w_arith.NatBounds.NaturalArithmetic_3
