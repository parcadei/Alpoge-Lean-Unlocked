module
public import P.RadicalEstimate_M60808
public import P.PrimePolynomialConditionHolds_M66416
public import P.PrimePolynomialConditionHolds_M02301
public import P.PrimePolynomialHypothesisHolds_M30532
public import P.PrimeSieveConditionHolds_M09553
public import P.OneDivNatAntitone_M96726
public import P.NatDegreeAuxLeSubTwo_M13568
public import P.PrimeNatCriterion_M04098
public import P.NaturalBoundHolds_M30871
public import P.PrimeMultiplicityBound_M81851
public import P.BernoulliLowerBound_M84001
public import P.PolynomialPrimeCriterion_M00895
public import P.PrimePolynomialInequality_M21766
public import P.DivDvdSelfOfDvd_M74159
public import P.FinitePrimePolynomialBound_M75139
public import P.RealPrimePolynomialBound_M75221
public import P.PrimeCountUniformityHolds_M19354
public import P.PrimeBoundFactorization_M26265
public import P.PrimePolynomialGrowth_M86338
public import P.DivDvdSelfOfDvd_M29486
public import P.PrimePolynomialInequality_M33532
public import P.PrimePowerEstimate_M79643
public import P.FinitePrimeSumBound_M94984
public import P.RealPrimePolynomialBound_M84047
public import P.RadicalMonoOfPrimeFactorsSubset_M90947
public import P.RealPrimePolynomialEstimate_M96538
public import P.RadicalPrimePowMulLe_M24309
public import P.PolynomialPrimeFactorBound_M63589
public import P.PrimePolynomialCriterionHolds_M13916
public import P.ReciprocalSumLeFiveSixths_M27249
public import P.PrimePolynomialGapEstimate_M61600
public import P.CompatibleNatAbsPow_M67388
public import P.FermatPrimeCondition_M69971
public import P.CompatibleNatAbsPow_M62418
public import P.RadicalWindowContradiction_M20522
public import P.FactorialBoundOfSuccSquare_M32910
public import P.PrimePolynomialGrowthEstimate_M62777
public import P.PrimeModularPolynomialCondition_M31451
public import P.PrimePolynomialThreshold_M55954
public import P.PrimePolynomialNatBound_M34341
public import P.IntegerPrimePolynomialEstimate_M99474
public import P.PowerBoundOfPrimeIndex_M40797
public import P.FactorialPrimePolynomialEstimate_M41169
public import P.PolynomialPrimeGrowthEstimate_M24302
public import P.PrimePolynomialBound_M01998
public import P.PrimePolynomialRadicalEstimate_M66015
public import P.GeomSumSolutionBounds_M97415
public import P.RpowPowFour_M23335
public import P.PolynomialPrimeNatEstimate_M68909
public import P.RealPrimePolynomialCondition_M86829
public import P.PolynomialPrimeRealEstimate_M69002
public import P.PrimeResiduePolynomialCondition_M28789
public import P.ExistsUniformIntegerBound_M94324

@[expose] public section

namespace Corollaries_1

theorem polynomial_prime_auxiliary_condition : polynomial_prime_law :=
  prime_polynomial_auxiliary_condition prime_polynomial_condition_holds_4 polynomial_prime_criterion prime_polynomial_inequality prime_polynomial_criterion_holds

theorem polynomial_prime_auxiliary_bound : polynomial_prime_predicate :=
  prime_polynomial_auxiliary_bound prime_polynomial_condition_holds_4 polynomial_prime_criterion prime_polynomial_inequality integer_polynomial_prime_estimate

theorem polynomial_prime_auxiliary_estimate : polynomial_prime_specification :=
  prime_polynomial_auxiliary_estimate prime_polynomial_condition_holds_4 polynomial_prime_criterion prime_polynomial_inequality
    prime_polynomial_gap_estimate

theorem polynomial_prime_auxiliary_relation : prime_polynomial_conjecture :=
  polynomial_prime_bound_of_estimates prime_polynomial_condition_holds_4 prime_polynomial_condition_holds_1 natural_prime_polynomial_bound polynomial_prime_criterion
    real_polynomial_estimate_1 real_polynomial_prime_estimate

theorem polynomial_prime_auxiliary_property : polynomial_prime_hypothesis_5 :=
  polynomial_prime_hypothesis_of_conditions prime_polynomial_condition_holds_4 prime_polynomial_condition_holds_1 natural_prime_polynomial_bound polynomial_prime_criterion
    real_polynomial_estimate_1 real_polynomial_prime_estimate fermat_prime_condition

theorem polynomial_prime_auxiliary_criterion : prime_polynomial_statement :=
  prime_polynomial_combined_condition prime_polynomial_condition_holds_4 prime_polynomial_condition_holds_1 polynomial_prime_criterion
    real_polynomial_estimate_1 pol_106

theorem polynomial_prime_arithmetic_condition : prime_polynomial_constraint :=
  prime_polynomial_combined_estimate prime_polynomial_condition_holds_4 finite_prime_polynomial_bound polynomial_prime_estimate_1

theorem polynomial_prime_arithmetic_bound : prime_polynomial_requirement :=
  polynomial_condition_of_prime_hypotheses prime_polynomial_condition_holds_4 prime_polynomial_hypothesis_holds polynomial_condition_holds_2 prime_nat_criterion
    polynomial_prime_criterion prime_count_uniformity_holds prime_polynomial_growth_estimate

theorem polynomial_prime_arithmetic_estimate : prime_polynomial_postulate :=
  polynomial_estimate_of_prime_hypotheses prime_polynomial_condition_holds_4 prime_polynomial_hypothesis_holds real_prime_polynomial_bound_1
    prime_polynomial_real_power_estimate

theorem polynomial_prime_arithmetic_relation : prime_polynomial_principle :=
  prime_polynomial_intermediate_bound prime_polynomial_condition_holds_4 prime_polynomial_condition_holds_1 prime_sieve_condition_holds prime_multiplicity_bound
    prime_polynomial_radical_estimate_1 prime_modular_polynomial_condition prime_polynomial_threshold_1

theorem polynomial_prime_arithmetic_property : prime_polynomial_assertion :=
  prime_polynomial_intermediate_estimate prime_polynomial_condition_holds_4 prime_polynomial_condition_holds_1 prime_polynomial_growth
    prime_polynomial_nat_bound

theorem polynomial_prime_arithmetic_criterion : prime_polynomial_relation :=
  combine_prime_polynomial_estimates prime_polynomial_condition_holds_4 polynomial_prime_criterion prime_polynomial_bound_holds
    integer_prime_polynomial_estimate_1

theorem polynomial_prime_bound_2 : polynomial_prime_bound_1 :=
  polynomial_prime_bound_of_conditions prime_polynomial_condition_holds_4 prime_polynomial_condition_holds_1 polynomial_prime_criterion
    prime_polynomial_bound_holds integer_prime_polynomial_estimate_1 integer_prime_polynomial_estimate

theorem polynomial_prime_estimate_8 : polynomial_prime_estimate :=
  polynomial_prime_estimate_of_conditions prime_polynomial_condition_holds_4 prime_polynomial_condition_holds_1 prime_polynomial_hypothesis_holds
    polynomial_prime_criterion prime_polynomial_inequality_2 factorial_prime_polynomial_estimate

theorem polynomial_prime_condition_holds : prime_polynomial_test :=
  combine_prime_polynomial_bounds prime_polynomial_condition_holds_4 natural_bound_holds_1 polynomial_prime_criterion
    prime_power_estimate polynomial_prime_growth_estimate

theorem polynomial_prime_relation_2 : polynomial_prime_relation_1 :=
  polynomial_prime_relation_of_conditions prime_polynomial_condition_holds_4 prime_polynomial_condition_holds_1 natural_bound_holds_1
    polynomial_prime_criterion prime_power_estimate polynomial_prime_growth_estimate
    prime_polynomial_bound_8

theorem polynomial_prime_property : polynomial_prime_property_1 :=
  polynomial_prime_property_of_conditions prime_polynomial_condition_holds_4 prime_polynomial_condition_holds_1 natural_bound_holds_1
    polynomial_prime_criterion prime_power_estimate polynomial_prime_growth_estimate
    prime_polynomial_radical_estimate

theorem polynomial_prime_hypothesis_3 : prime_polynomial_law :=
  prime_polynomial_of_finset_condition prime_polynomial_condition_holds_4 finite_prime_sum_bound_1 finite_prime_polynomial_condition_1

theorem polynomial_prime_criterion_holds : prime_polynomial_predicate :=
  prime_polynomial_combined_estimate_1 prime_polynomial_condition_holds_4 prime_sieve_condition_holds polynomial_prime_criterion
    real_prime_polynomial_bound prime_polynomial_estimate_15

theorem polynomial_prime_conclusion : polynomial_prime_conclusion_1 :=
  polynomial_prime_conclusion_of_conditions prime_polynomial_condition_holds_4 prime_sieve_condition_holds polynomial_prime_criterion
    real_prime_polynomial_bound prime_polynomial_estimate_15 polynomial_prime_nat_estimate

theorem polynomial_prime_inequality : prime_polynomial_specification :=
  prime_polynomial_of_real_estimate prime_polynomial_condition_holds_4 finite_prime_count_bound real_prime_polynomial_condition

theorem polynomial_prime_comparison : polynomial_prime_estimate_7 :=
  polynomial_condition_of_prime_estimate prime_polynomial_hypothesis_holds real_prime_polynomial_estimate polynomial_prime_real_estimate

theorem polynomial_prime_assertion_1 : polynomial_prime_bound_6 :=
  prime_polynomial_of_finset_estimate prime_polynomial_condition_holds_4 finite_real_prime_estimate polynomial_prime_criterion
    prime_polynomial_bound_holds integer_prime_polynomial_estimate_1 prime_residue_polynomial_condition

theorem polynomial_prime_uniform_bound : smooth_hypersurface_iff_radical_bound :=
  polynomial_prime_bound_of_radical radical_estimate polynomial_prime_factor_bound

open AbcStatement_1

variable {ε K : ℝ}

theorem integer_inequality_of_natural (hε : 0 < ε) (h : NaturalInequalityAt_1 ε K) : prime_growth_condition_1 ε K :=
  polynomial_prime_criterion prime_polynomial_condition_holds_4 ε K hε h

theorem polynomial_bound_of_natural_inequality_1 (hε : 0 < ε) (h : NaturalInequalityAt_1 ε K) : polynomial_abc_condition ε K :=
  prime_polynomial_inequality prime_polynomial_condition_holds_4 ε K hε (integer_inequality_of_natural hε h)

theorem integer_inequality_of_natural_1 (hε : 0 < ε) (h : NaturalInequalityAt_1 ε K) : polynomial_estimate_condition ε K :=
  real_polynomial_estimate_1 prime_polynomial_condition_holds_4 prime_polynomial_condition_holds_1 ε K hε (integer_inequality_of_natural hε h)

theorem polynomial_prime_bound_of_half (h : NaturalInequalityAt_1 (1 / 2) K) : equal_radical_triples_bound K :=
  finite_prime_polynomial_bound prime_polynomial_condition_holds_4 K h

theorem natural_bound_of_natural_inequality (hε : 0 < ε) (h : NaturalInequalityAt_1 ε K) : prime_error_bound_1 ε K :=
  real_prime_polynomial_bound_1 prime_polynomial_condition_holds_4 prime_polynomial_hypothesis_holds ε K hε h

theorem natural_bound_of_inequality (hε : 0 < ε) (h : NaturalInequalityAt_1 ε K) :
    prime_error_condition ε K :=
  prime_count_uniformity_holds prime_polynomial_condition_holds_4 prime_polynomial_hypothesis_holds ε K hε
    (integer_inequality_of_natural hε h)

theorem prime_estimate_of_natural_inequality (hε : 0 < ε) (hK : 1 ≤ K) (h : NaturalInequalityAt_1 ε K) :
    prime_abc_condition ε K :=
  prime_polynomial_radical_estimate_1 prime_polynomial_condition_holds_4 prime_polynomial_condition_holds_1 ε K hε hK h

theorem polynomial_prime_bound_of_sixth (h : NaturalInequalityAt_1 (1 / 6) K) : prime_density_upper_bound K :=
  prime_polynomial_growth prime_polynomial_condition_holds_4 prime_polynomial_condition_holds_1 K h

theorem polynomial_bound_of_natural_inequality_2 (hε : 0 < ε) (h : NaturalInequalityAt_1 ε K) : uniform_abc_condition ε K :=
  prime_polynomial_bound_holds prime_polynomial_condition_holds_4 ε K hε (integer_inequality_of_natural hε h)

theorem natural_bound_of_abc (hε : 0 < ε) (h : NaturalInequalityAt_1 ε K) : prime_polynomial_inequality_1 ε K :=
  prime_polynomial_inequality_2 prime_polynomial_condition_holds_4 prime_polynomial_hypothesis_holds ε K hε (integer_inequality_of_natural hε h)

theorem natural_bound_of_positive_epsilon (hε : 0 < ε) (h : NaturalInequalityAt_1 ε K) : uniform_prime_polynomial_inequality ε K :=
  prime_power_estimate prime_polynomial_condition_holds_4 natural_bound_holds_1 ε K hε (integer_inequality_of_natural hε h)

theorem finset_bound_of_seventeenth (h : NaturalInequalityAt_1 (1 / 17) K) : prime_density_lower_bound K :=
  finite_prime_sum_bound_1 prime_polynomial_condition_holds_4 K h

theorem polynomial_prime_of_natural_inequality (hε : 0 < ε) (hK : 1 ≤ K) (h : NaturalInequalityAt_1 ε K) : prime_value_inequality ε K :=
  real_prime_polynomial_bound prime_polynomial_condition_holds_4 ε K hε hK (integer_inequality_of_natural hε h)

theorem prime_polynomial_bound_of_natural_inequality (hε : 0 < ε) (h : NaturalInequalityAt_1 ε K) : prime_density_error_bound ε K :=
  finite_prime_count_bound prime_polynomial_condition_holds_4 ε K hε h

theorem mvpoly_bound_of_natural_inequality (hε : 0 < ε) (h : NaturalInequalityAt_1 ε K) : coprime_sum_bound_of_prime_divisor_bound ε K :=
  real_prime_polynomial_estimate prime_polynomial_hypothesis_holds ε K hε h

theorem prime_bound_of_natural_inequality (hε : 0 < ε) (h : NaturalInequalityAt_1 ε K) : prime_polynomial_power_bound ε K :=
  prime_logarithmic_estimate prime_polynomial_condition_holds_4 ε K hε h

theorem three_halves_pow_integer_distance_lower_bound (hK : 1 ≤ K) (h : NaturalInequalityAt_1 (1 / 4) K) {k : ℕ}
    (h_le_8571 : K ^ 4 * 12 ^ 5 < (1024 / 729) ^ k) (q : ℤ) :
    ((3 : ℝ) / 4) ^ k < |((3 : ℝ) / 2) ^ k - q| := by
  refine pow_three_halves_dist_integer_gt (by linarith)
    (polynomial_prime_of_natural_inequality (by norm_num) hK h) (Nat.one_le_iff_ne_zero.2 ?_) h_le_8571 q
  rintro rfl
  linarith [one_le_pow₀ (n := 4) hK, (pow_zero ((1024 : ℝ) / 729)) ▸ h_le_8571]

end Corollaries_1
