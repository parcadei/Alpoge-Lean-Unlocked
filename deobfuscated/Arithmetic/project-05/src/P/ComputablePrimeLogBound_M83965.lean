module
public import P.FibonacciPrimeSquareObstruction_M01947
public import P.PrimePolynomialConditionHolds_M02301
public import P.FibPrimeCongruence_M36027
public import P.LegendreSymFiveEqIte_M42038
public import P.PrimeResidueCriterion_M46130
public import P.FibMulModSq_M39469
public import P.PrimeSqDvdFibLinearTerm_M48171
public import P.PrimeBoundPosNotDvd_M83942
public import P.ExistsPrimeQuotientDvdOfProperDivisor_M98819
public import P.BoundOfDisjointPrimeSupports_M55281
public import P.PrimeResidueEstimate_M43294
public import P.PrimeBoundFactorization_M51356
public import P.LogProductPowerLe_M66169
public import P.EqOfLeOfCoatom_M11532
public import P.PrimrecNatPow_M46730

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 w_arith.FiniteIndexFilters

theorem computable_prime_log_bound {K : ℕ → ℕ} (hK : growth_bound_condition K) :
    log_le_scaled_fibonacci_prime_count 10 (pow_two_prime_log_cutoff_bound (K 63)) ∧ Computable pow_two_prime_log_cutoff_bound :=
  ⟨fibonacci_prime_square_obstruction hK prime_polynomial_condition_holds_1 prime_residue_condition_43 reciprocal_prime_tail_estimate
      prime_residue_estimate_10
      (natural_prime_condition (prime_residue_criterion_2 fib_prime_congruence five_pow_half_residue_criterion)
        (fibonacci_prime_residue_condition fib_mul_mod_sq))
      prime_log_effective_bound fibonacci_threshold_from_log_estimate fib_bound_of_nondivisibility,
    prime_log_estimate_2⟩

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
