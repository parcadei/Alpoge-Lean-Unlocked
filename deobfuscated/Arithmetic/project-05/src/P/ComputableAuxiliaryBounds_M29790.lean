module
public import P.FiniteBoundOfFactorialAndPrimeBounds_M80993
public import P.SquarefulFactorMulSqLe_M27098
public import P.RadicalProdLe_M79678
public import P.ModifyIdealEqProdPrimePowers_M30345
public import P.PrimeEstimateOfUniformTableBound_M64782
public import P.EtaleEvalMemMinimalPrime_M80441
public import P.OneLeNaturalRadical_M76086
public import P.PeriodQuadraticExpansion_M77291
public import P.AbsMonomialLe_M36497
public import P.PowEqRpowMulRpow_M17776
public import P.ComputableNatMul_M39128

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 w_arith.FiniteIndexFilters

variable {T : ℕ → ℕ → ℕ}

theorem integer_ring_condition_of_bound_1 (hT : uniform_table_bound T) : prime_estimate_bound (recursive_parameter_bound_2 T) :=
  integer_bound_of_prime_condition hT prime_estimate_of_uniform_table_bound

theorem finite_selection_of_threshold (hT : uniform_table_bound T) :
    consecutive_product_radical_bound (iterated_bound T) :=
  finite_bound_of_factorial_and_prime_bounds hT prime_estimate_of_uniform_table_bound rising_factorial_coeff_le prime_degree_bound_4

theorem finite_sieve_of_threshold (hT : uniform_table_bound T) :
    prime_counting_bound (iterated_index_bound_1 T) :=
  finite_sieve_of_effective_bound hT prime_estimate_of_uniform_table_bound rising_factorial_coeff_le prime_degree_bound_4
    finite_prime_set_condition_3 radical_prod_le effective_polynomial_sieve

theorem prime_sieve_of_threshold (hT : uniform_table_bound T) : polynomial_prime_threshold (height_iteration_bound_1 T) :=
  prime_sieve_of_coefficient_bound hT prime_estimate_of_uniform_table_bound prime_product_estimate_1 prime_coefficient_criterion prime_sieve_bound_transfer_holds

theorem computable_auxiliary_bounds_3 (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => recursive_parameter_bound_2 T x.1 x.2.1 x.2.2) ∧
      Computable₂ (iterated_bound T) ∧ Computable₂ (iterated_index_bound_1 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => height_iteration_bound_1 T x.1 x.2.1 x.2.2) :=
  effective_prime_polynomial_condition T hT

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
