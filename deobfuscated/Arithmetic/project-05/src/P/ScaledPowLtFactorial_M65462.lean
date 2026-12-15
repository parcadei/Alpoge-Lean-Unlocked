module
public import P.LogarithmicCardBound_M27764

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1

open scoped Nat

def effective_factorial_shift_bound : Prop :=
  radical_le_four_pow_largest_prime_factor → logarithmic_bound_condition_1 → ∀ K₀ : ℕ, prime_polynomial_inequality_1 1 K₀ →
    log_threshold_condition (logarithmic_size_bound K₀)

def effective_count_base_bound : Prop :=
  radical_le_four_pow_largest_prime_factor → ∀ K₀ : ℕ, uniform_abc_condition 1 K₀ →
    uniform_log_threshold (scaled_logarithmic_bound K₀)

def finite_count_condition : Prop :=
  ∀ (D : Finset ℕ) (t : ℕ → ℤ) (y : ℤ),
    y ^ 2 * |∏ d ∈ D, (y + t d) - y ^ D.card - (∑ d ∈ D, t d) * y ^ (D.card - 1)| ≤
      (∏ d ∈ D, (1 + |t d|)) * |y| ^ D.card

def scaled_pow_lt_factorial : Prop :=
  ∀ A B n : ℕ, 1 ≤ A → 1 ≤ B → 4 * A * B ^ 2 ≤ n → A * B ^ n < n !

def uniform_count_bound_of_family : Prop :=
  prime_polynomial_estimate_condition → finite_count_condition → scaled_pow_lt_factorial → ∀ K : ℕ → ℕ,
    (∀ k : ℕ, 2 ≤ k → prime_error_condition (1 / (((k - 1 : ℕ) : ℝ) + 1)) (K (k - 1))) →
      logarithmic_count_bound_2 K

def count_threshold_of_uniform_bound : Prop :=
  ∀ K : ℕ → ℕ, logarithmic_count_bound_2 K → log_growth_condition_2 (iterated_size_bound_1 K)

def finite_natural_set_condition : Prop :=
  Primrec₂ logarithmic_size_bound ∧
    Primrec (fun p : ℕ × ℕ × ℕ => scaled_logarithmic_bound p.1 p.2.1 p.2.2)

def finite_natural_set_bound : Prop :=
  Primrec (fun p : ℕ × ℕ × ℕ => logarithmic_card_bound p.1 p.2.1 p.2.2) ∧
    ∀ K : ℕ → ℕ, Computable K → Computable (iterated_size_bound_1 K)

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
