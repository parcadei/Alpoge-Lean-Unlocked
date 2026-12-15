module
public import P.ModifyIdeal_M58571
public import P.LogParameterIntegrality_M95130
public import P.PrimeBound_M29757

@[expose] public section

namespace w_arith.FiniteIndexFilters

open AbcStatement_1 Corollaries_1

def real_log_growth_condition : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * n * Real.log n ≤ log_parameter_integrality ((Nat.factorial n : ℤ) + b).natAbs

def real_log_bound_condition : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * n ≤ log_parameter_integrality ((a : ℤ) ^ n + b).natAbs

def radical_le_four_pow_largest_prime_factor : Prop := ∀ m : ℕ, naturalRadical_1 m ≤ 4 ^ log_parameter_integrality m

def logarithmic_bound_condition_1 : Prop :=
  ∀ n : ℕ, (n : ℝ) * Real.log n - n ≤ Real.log (Nat.factorial n)

def factorial_shift_log_lower_bound : Prop :=
  radical_le_four_pow_largest_prime_factor → logarithmic_bound_condition_1 → (∃ K, prime_polynomial_inequality_1 1 K) →
    real_log_growth_condition

def real_logarithm_condition : Prop := radical_le_four_pow_largest_prime_factor → section_product_condition → real_log_bound_condition

end w_arith.FiniteIndexFilters
