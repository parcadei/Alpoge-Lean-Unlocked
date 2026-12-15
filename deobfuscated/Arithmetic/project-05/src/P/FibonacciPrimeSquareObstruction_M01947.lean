module
public import P.PowTwoPrimeLogCutoffBound_M92472
public import P.IntegerInequalityOfNatural_M75014

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 w_arith.FiniteIndexFilters

theorem fibonacci_prime_square_obstruction {K : ℕ → ℕ} (hK : growth_bound_condition K)
    (h_le_4834 : prime_polynomial_condition_1) (h_arg_84 : fib_simple_prime_part_product_bound) (abc_polynomial_bound : reciprocal_prime_tail_bound)
    (h_arg_11423 : prime_residue_condition)
    (h_loc_20957 : ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → prime_residue_condition_16 p n →
      ¬ p ^ 2 ∣ Nat.fib (prime_cutoff p))
    (h₁ : effective_prime_log_estimate) (h₂ : fibonacci_threshold_of_log_bound)
    (h₃ : fibonacci_bound_of_prime_nondivisibility) :
    log_le_scaled_fibonacci_prime_count 10 (pow_two_prime_log_cutoff_bound (K 63)) := by
  have hε : (1 : ℝ) / (((63 : ℕ) : ℝ) + 1) = 1 / 64 := by norm_num
  have hB := natural_bound_of_positive_epsilon (by positivity) (hK 63)
  rw [hε] at hB
  exact h₃ _ (h₂ _ (h₁ h_le_4834 _ hB) h_arg_84 abc_polynomial_bound h_arg_11423) h_loc_20957 h_arg_11423

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
