module
public import P.PrimeEstimateOfTableBound_M18976

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 w_arith.FiniteIndexFilters

variable {T : ℕ → ℕ → ℕ}

theorem integer_bound_of_prime_condition (hT : uniform_table_bound T) (h : prime_estimate_of_table_bound) :
    prime_estimate_bound (recursive_parameter_bound_2 T) :=
  h T hT

theorem finite_bound_of_factorial_and_prime_bounds (hT : uniform_table_bound T) (h₁ : prime_estimate_of_table_bound)
    (h₂ : rising_factorial_coeff_bound) (h₃ : prime_degree_condition_1) :
    consecutive_product_radical_bound (iterated_bound T) :=
  h₃ h₂ _ (h₁ T hT)

theorem finite_sieve_of_effective_bound (hT : uniform_table_bound T) (h₁ : prime_estimate_of_table_bound)
    (h₂ : rising_factorial_coeff_bound) (h₃ : prime_degree_condition_1) (h₄ : powerful_part_mul_radical_sq_bound)
    (h₅ : finite_selection_condition_1) (h₆ : effective_polynomial_sieve_bound) :
    prime_counting_bound (iterated_index_bound_1 T) :=
  h₆ h₄ h₅ _ (finite_bound_of_factorial_and_prime_bounds hT h₁ h₂ h₃)

theorem prime_sieve_of_coefficient_bound (hT : uniform_table_bound T) (h₁ : prime_estimate_of_table_bound) (h₂ : prime_product_bound)
    (h₃ : prime_coefficient_condition) (h₄ : prime_sieve_bound_transfer) : polynomial_prime_threshold (height_iteration_bound_1 T) :=
  h₄ h₂ h₃ _ (h₁ T hT)

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
