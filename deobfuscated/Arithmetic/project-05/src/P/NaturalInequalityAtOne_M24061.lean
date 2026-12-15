module
public import P.ScaledPowLtFactorial_M65462
public import P.IntegerInequalityOfNatural_M75014

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1

theorem natural_inequality_at_one {K : ℕ → ℕ} (hK : growth_bound_condition K) : NaturalInequalityAt_1 1 (K 0) := by
  simpa using hK 0

theorem log_estimate_of_factorial_shift {K : ℕ → ℕ} (hK : growth_bound_condition K)
    (h₁ : radical_le_four_pow_largest_prime_factor) (h₂ : logarithmic_bound_condition_1) (h₃ : effective_factorial_shift_bound) :
    log_threshold_condition (logarithmic_size_bound (K 0)) :=
  h₃ h₁ h₂ (K 0) (natural_bound_of_abc one_pos (natural_inequality_at_one hK))

theorem log_count_of_base_bound {K : ℕ → ℕ} (hK : growth_bound_condition K)
    (h₁ : radical_le_four_pow_largest_prime_factor) (h₂ : effective_count_base_bound) :
    uniform_log_threshold (scaled_logarithmic_bound (K 0)) :=
  h₂ h₁ (K 0) (polynomial_bound_of_natural_inequality_2 one_pos (natural_inequality_at_one hK))

theorem finite_count_of_uniform_bound {K : ℕ → ℕ} (hK : growth_bound_condition K)
    (h₁ : prime_polynomial_estimate_condition) (h₂ : finite_count_condition) (h₃ : scaled_pow_lt_factorial)
    (h₄ : uniform_count_bound_of_family) (h₅ : count_threshold_of_uniform_bound) :
    log_growth_condition_2 (iterated_size_bound_1 K) :=
  h₅ K (h₄ h₁ h₂ h₃ K fun k _ => natural_bound_of_inequality (by positivity) (hK (k - 1)))

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
