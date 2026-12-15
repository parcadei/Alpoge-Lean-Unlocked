module
public import P.IntegerBoundsOfPolynomialThresholds_M56582
public import P.ToricDedekindCorollary_M55729
public import P.OneLeCoeffBound_M51785
public import P.LogarithmicGrowth_M61466
public import P.LogExpGrowthEstimate_M38069
public import P.UniformBoundOfParameterBounds_M72485
public import P.NaturalParameterEstimateOfLogGrowth_M34658
public import P.PolynomialEstimateOfLogGrowth_M24559
public import P.IntegerPrimePolynomialCondition_M11547
public import P.CoeNnnormComplexIntCast_M74263
public import P.AevalMapOfCommutingSquare_M62301
public import P.FinitePolynomialFamilyCriterion_M98381
public import P.OneLtLogThree_M01020
public import P.AbsEvalLeOfCoeffBound_M87994
public import P.FiniteRealEstimate_M25817
public import P.PrimePolynomialBoundCast_M64850
public import P.PeriodQuadraticExpansion_M43907
public import P.CastResultantDerivative_M48553
public import P.AbsSylvesterEntryLe_M31268
public import P.FactorialExponentialBound_M23376
public import P.ProdPrimeFactorPowsLe_M19129
public import P.LeScaledRootOfThreshold_M87096
public import P.FiniteSetEstimate_M43836
public import P.FiniteBoundOfAuxiliaryEstimate_M32930
public import P.IntegerBoundOfModularRoots_M68089
public import P.ProductRpowBound_M50288
public import P.MulRegularizedRpowLe_M87179
public import P.PrimrecPow_M77381
public import P.PrimrecPow_M83820
public import P.ComputablePolynomialBound_M28456
public import P.ComputableSuccFst_M06964

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial w_arith.FiniteIndexFilters.ExplicitInequalities_1

variable {T : ℕ → ℕ → ℕ}

theorem arithmetic_bound_of_height (hT : uniform_table_bound T) : uniform_polynomial_bound_condition_2 (recursive_parameter_bound_2 T) :=
  natural_parameter_estimate_of_log_growth polynomial_log_estimate logarithmic_growth log_exp_growth_estimate T hT

theorem integer_estimate_of_core_bound (hT : uniform_table_bound T) : integer_polynomial_bound_condition (polynomial_iteration_bound T) :=
  polynomial_estimate_of_log_growth polynomial_log_estimate logarithmic_growth exp_log_power_bound T hT

theorem paired_integer_estimate_of_core_bound (hT : uniform_table_bound T) : computable_polynomial_bounds (derived_polynomial_bound T) (integral_polynomial_bound T) :=
  integer_bounds_of_polynomial_thresholds polynomial_thresholds_combined
    (coefficient_threshold_of_shift_bounds (separable_shift_product_of_finite_roots finite_root_criterion) (exclude_three_values_of_thresholds finite_polynomial_family_criterion log_threshold_lower_bound_1)
      finite_real_estimate_1)
    (polynomial_bound_of_prime_divisors (prime_divisor_of_reduction prime_reduction finite_integer_set_bound) (polynomial_coprime_of_prime_condition prime_polynomial_bound)
      (moebius_error_of_prime_condition polynomial_count_abs_sub_le) polynomial_count_abs_sub_le
      (integer_bound_of_modular_roots (roots_mod_pow_bound_of_bezout root_count_is_multiplicative (bounded_bezout_of_resultant bezout_resultant_derivative abs_resultant_le)
        polynomial_reduction_condition_holds_1 polynomial_root_mod_prime_holds) finite_evaluation)
      (prime_factor_bound_of_finite_evaluation finite_evaluation) (finite_bound_of_auxiliary_estimate finite_set_estimate_8) finite_set_estimate_8) hT

theorem prime_integer_condition : polynomial_prime_estimate_2 := integer_prime_polynomial_condition

theorem infinite_primes_squarefree_eval (hT : uniform_table_bound T) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) (hl : avoids_prime_squares_on_units f) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite := by
  have hA := hT (3 * f.natDegree + 1) 3 (by omega)
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
  rw [h4] at hA
  exact infinite_squarefree_prime_values hsep hr hl hA

theorem computable_squarefree_bounds_of_computable (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => recursive_parameter_bound_2 T x.1 x.2.1 x.2.2) ∧ Computable₂ (polynomial_iteration_bound T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => derived_polynomial_bound T x.1 x.2.1 x.2.2) ∧ Computable (integral_polynomial_bound T) :=
  computable_integer_thresholds (ternary_threshold_of_polynomial_threshold polynomial_threshold_computable recursive_threshold_condition)
    computable_auxiliary_bounds_1 hT

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
