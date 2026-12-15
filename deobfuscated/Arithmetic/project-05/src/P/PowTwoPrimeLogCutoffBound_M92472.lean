module
public import P.PrimeResidueCondition_M73343
public import P.GrowthBoundCondition_M23405

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 w_arith.FiniteIndexFilters

def prime_log_cutoff (k : ℕ) : ℕ := (3600 * k) ^ 2

def prime_log_bound (C : ℕ) : ℕ := 27 * (48 * C + 101)

def pow_two_prime_log_cutoff_bound (k : ℕ) : ℕ := 2 ^ (prime_log_bound (prime_log_cutoff k) + 2)

def prime_log_bound_5 (C : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib n / prime_bound_1 (Nat.fib n) : ℕ) : ℝ) ≤ (C : ℝ) * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ)

def prime_log_threshold (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) ≤ 5 * ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ prime_residue_condition_16 p n}.ncard : ℝ)

def log_le_scaled_fibonacci_prime_count (c X₀ : ℕ) : Prop :=
  ∀ X : ℕ, X₀ ≤ X →
    Real.log X ≤
      (c : ℝ) * ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (prime_cutoff p)}.ncard : ℝ)

def effective_prime_log_estimate : Prop :=
  prime_polynomial_condition_1 → ∀ k : ℕ, uniform_prime_polynomial_inequality (1 / 64) k → prime_log_bound_5 (prime_log_cutoff k)

def fibonacci_threshold_of_log_bound : Prop :=
  ∀ C : ℕ, prime_log_bound_5 C → fib_simple_prime_part_product_bound → reciprocal_prime_tail_bound → prime_residue_condition →
    prime_log_threshold (prime_log_bound C)

def fibonacci_bound_of_prime_nondivisibility : Prop :=
  ∀ N₀ : ℕ, prime_log_threshold N₀ →
    (∀ p n : ℕ, p ≠ 2 → p ≠ 5 → prime_residue_condition_16 p n → ¬ p ^ 2 ∣ Nat.fib (prime_cutoff p)) →
      prime_residue_condition → log_le_scaled_fibonacci_prime_count 10 (2 ^ (N₀ + 2))

def computable_prime_log_bound_1 : Prop := Computable pow_two_prime_log_cutoff_bound

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
