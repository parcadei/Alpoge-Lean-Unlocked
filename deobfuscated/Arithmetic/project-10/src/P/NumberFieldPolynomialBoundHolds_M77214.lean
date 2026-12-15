module
public import P.FiniteSetConditionHolds_M46336
public import P.CombinedFiniteSumEstimate_M17801
public import P.IntCastModModEq_M17092
public import P.PrimePowerIndicatorSumFormula_M21251
public import P.WeierstrassPrimeCriterion_M93246
public import P.SignedPairCountEstimate_M59022
public import P.PrimeProductOne_M54930
public import P.DisjointFactorizationSupport_M35384
public import P.SumRangeEqIccOfZero_M26292
public import P.WeierstrassPrimeIdealCriterion_M12255
public import P.EventualFinitePrimeEstimate_M80502
public import P.ConductorEqFinprodPrimePow_M04395
public import P.LocalCurveConditionHolds_M14125
public import P.ExistsMultipleRootCubic_M93676
public import P.WeierstrassChangeDivisibility_M50918
public import P.IsUnitTwoOfOddChar_M89690
public import P.WeierstrassVariableChangeReduction_M40742
public import P.PrimeDvdIffReductionZero_M98868
public import P.FiniteSupportConditionHolds_M51362
public import P.PrimrecPow_M94404
public import P.MeasureConditionOfLargeCubicTerm_M62801
public import P.PrimeFactorizationProperty_M07290
public import P.AbsInvariantLePairScale_M17845
public import P.PadicValEqOfModEq_M33443
public import P.FinitePrimeProductEstimate_M68911
public import P.ShortCurveDiscriminant_M05386
public import P.RpowNinetiethNegThirtySixth_M92239
public import P.SumRangeEqSumZmod_M48083
public import P.ModelDiscriminantNeZero_M69419
public import P.MoebiusSieveErrorBound_M07081
public import P.IntegerPairModulusPos_M17637
public import P.PrimeIdealCriterion_M94459
public import P.IntegerPairPrimeBound_M70426
public import P.PrimeReductionExponentBound_M99788
public import P.PrimeMeasureCountEstimate_M61615
public import P.SignedRegionSliceFormula_M14287
public import P.ExistsCurveWithSameInvariant_M46081
public import P.IsUnitOfCoprimeScaling_M05801
public import P.PrimeFinsetConditionHolds_M33611
public import P.InvariantSqDvdOfNotPrimePair_M46011
public import P.PowSixMulFactorizationDvd_M07697
public import P.PrimeLtFive_M41611
public import P.EmodToNatEqIffModEq_M00563
public import P.PrimeMeasureEstimate_M34695
public import P.PowDvdMulOfLeAdd_M06585
public import P.SumRangeSupportedOnMultiples_M23416
public import P.WeierstrassTranslationDivisibility_M33261
public import P.PrimePowSuccDvdMul_M05976
public import P.IntegerPairModulusPos_M75585
public import P.ScaledModulusPrimeCardLe_M57600
public import P.WeierstrassInvariantScale_M84638
public import P.IntegerPairModulusPos_M90832
public import P.PadicPowDvdIffLeValuation_M96800
public import P.PrimeModelInvariantBound_M67667
public import P.PrimeSupportWeightFormula_M61343
public import P.PadicPowDvdIffLeValuation_M24668
public import P.ArithmeticCountWeightOne_M15598
public import P.RpowDivOfLinearRelation_M94812
public import P.IsUnitIntCastOfNotDvd_M59621
public import P.DiscriminantEq_M41529
public import P.ReductionTypeChange_M10062
public import P.ValuationIntCast_M68468
public import P.WeierstrassPrimeCongruenceCriterion_M17908
public import P.PadicPowDvdIffLeValuation_M96814
public import P.HomCongruenceOfTraceNondegenerate_M21531
public import P.DvdVariableChangeParameters_M78388
public import P.SumIndicatorEqCardFilter_M96519
public import P.OddPrimeNotDvdFour_M59016
public import P.AbsSumMulMonotoneLe_M23862
public import P.SmallPrimeLatticeSumFormula_M19308
public import P.PrimePowerDvdOfMul_M09998
public import P.ArithmeticCountWeightOne_M61306

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open AbcStatement_1 Corollaries_1.PrimeWeights_3

theorem effective_prime_curve_estimate : curve_local_prime_condition :=
  local_ideal_reduction_lemma prime_ideal_curve_bound weierstrass_ideal_valuation_estimate
    (prime_reduction_exponent_bound prime_ideal_criterion_1 prime_ideal_condition_17)
    (star_orders_lifting prime_ideal_criterion_1) weierstrass_prime_property_holds

theorem effective_curve_prime_condition : curve_prime_asymptotic_estimate := local_weierstrass_classification effective_prime_curve_estimate

theorem effective_local_reduction_estimate : curve_prime_bound_condition :=
  weierstrass_reduction_uniqueness weierstrass_variable_change_reduction weierstrass_change_divisibility prime_curve_model_bound
    weierstrass_translation_divisibility

theorem effective_prime_curve_bound : curve_prime_asymptotic_comparison := prime_reduction_invariance effective_local_reduction_estimate

theorem effective_curve_prime_bound : curve_reduction_condition_2 :=
  weierstrass_prime_model_condition effective_prime_curve_bound (weierstrass_prime_ideal_criterion weierstrass_prime_property_holds)

theorem prime_finset_bound_spec : prime_family_bound_spec local_discriminant_exponent :=
  small_prime_ideal_estimate short_model_prime_bound weierstrass_prime_congruence_criterion
    weierstrass_prime_property_holds

theorem effective_prime_condition : curve_prime_valuation_condition_1 :=
  prime_model_invariant_bound effective_curve_prime_condition
    (prime_ideal_curve_condition prime_ideal_model_estimate curve_prime_ideal_estimate weierstrass_prime_property_holds)

theorem effective_weierstrass_reduction : curve_prime_asymptotic_limit :=
  weierstrass_conductor_formula_1 effective_prime_condition

theorem effective_local_curve_bound : curve_prime_order_condition :=
  weierstrass_prime_criterion_3 weierstrass_curve_identity rational_model_prime_condition
    local_curve_condition_holds effective_weierstrass_reduction

theorem finite_prime_test_correct : factorization_products_congr_mod_sixth_power := prime_factor_count_condition local_prime_count_properties

theorem prime_set_computation_spec : arithmetic_count_weight_multiplicativity :=
  prime_finset_estimate_5 integer_sum_measure_formula finite_prime_test_correct prime_finset_condition_holds

theorem prime_enumeration_bound : prime_count_condition_2 :=
  prime_geometric_sum_bound
    (prime_support_weight_formula prime_divisibility_split (prime_residue_measure_estimate moebius_sieve_error_bound)
      prime_power_indicator_sum_formula
      (scaled_prime_pair_measure_formula moebius_sieve_error_bound (prime_residue_measure_estimate moebius_sieve_error_bound)))
    algebraic_finiteness_criterion

theorem effective_finite_prime_bound : prime_finset_estimate_9 := small_prime_lattice_sum_formula small_prime_measure_bound

theorem prime_set_bound_holds_1 : small_prime_weight_series_bounds := finite_prime_weight_estimate effective_finite_prime_bound

theorem finite_prime_decision_correct : prime_set_estimate :=
  prime_sum_tail_estimate prime_set_computation_spec
    (prime_weight_product_bound prime_set_computation_spec finite_support_condition_holds prime_enumeration_bound
      prime_set_bound_holds_1)
    prime_enumeration_bound prime_set_bound_holds_1

theorem effective_natural_prime_estimate : curve_prime_asymptotic_equivalence :=
  finite_prime_product_estimate finite_prime_decision_correct algebraic_finiteness_criterion prime_set_bound_holds_1
    real_estimate_holds

theorem number_field_polynomial_bound_holds : number_field_polynomial_bound_1 :=
  polynomial_relation_holds_6
    (prime_measure_estimate_5 prime_measure_count_estimate signed_region_slice_formula finite_residue_sum_estimate
      finite_real_condition_of_measure real_estimate_holds extended_measure_condition_holds finite_measure_condition_holds_3)
    real_estimate_holds

theorem finite_bound_of_two_estimates (C₁ C₂ : ℕ → ℕ) (h₁ : uniform_finite_set_bound C₁)
    (h₂ : dedekind_ideal_count_condition C₂) : prime_count_bounds C₁ C₂ :=
  combined_finite_sum_estimate h₁ h₂ (finite_set_computability_property computable_finite_sum_bound) computable_finite_sum_bound
    finite_measure_condition_holds_3 prime_factorization_property
    (prime_pair_weight_bound
      (prime_factor_sum_identity prime_factorization_property finite_support_condition_holds)
      (prime_support_estimate prime_factorization_property finite_support_condition_holds)
      prime_finset_condition_holds)
    (prime_pair_count_bound_1 number_field_polynomial_bound_holds finite_prime_test_correct prime_finset_condition_holds)
    (prime_support_estimate_3 integer_pair_prime_bound
      (prime_support_bound prime_factorization_property) prime_factorization_property)
    integer_pair_modulus_bound prime_pair_scaling_bound finite_prime_real_estimate finite_prime_sum_bound

theorem effective_prime_model_condition : curve_prime_asymptotic_condition :=
  weierstrass_prime_estimate_of_finite_sums finite_set_condition_holds_4 finite_count_bound_of_measure_and_field_bounds
    finite_bound_of_two_estimates (finite_set_computability_property computable_finite_sum_bound) real_estimate_holds
    finite_prime_decision_correct prime_pair_count_bound prime_finset_comparison

theorem weierstrass_prime_condition_holds : weierstrass_prime_condition_7 :=
  weierstrass_prime_condition_of_local_bounds effective_prime_model_condition
    prime_finset_bound_spec effective_local_curve_bound

theorem effective_curve_reduction_bound : curve_prime_asymptotic_bound :=
  prime_bound_of_weierstrass_prime_condition weierstrass_prime_condition_holds

theorem weierstrass_prime_asymptotics_holds : weierstrass_prime_asymptotics :=
  weierstrass_prime_asymptotics_of_estimates effective_curve_reduction_bound effective_natural_prime_estimate
    prime_finset_bound_spec eventual_finite_prime_estimate

theorem computability_condition : local_model_condition_1 :=
  primitive_recursive_prime_bound computability_condition_holds_1

theorem exists_computable_family_bound (hA : computable_natural_inequality_threshold)
    (hC : ∃ C : ℕ → ℕ, Computable C ∧ uniform_measure_bound C) :
    ∃ D : ℕ → ℕ, Computable D ∧ prime_reduction_bound_2 D := by
  obtain ⟨K, hK, hK'⟩ := hA
  obtain ⟨C, hC, hC'⟩ := hC
  exact ⟨_, computability_condition K C hK hC, weierstrass_prime_condition_holds K C hK' hC'⟩

end Corollaries_1.ConductorCount_1
