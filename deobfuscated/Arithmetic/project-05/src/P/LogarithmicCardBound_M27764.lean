module
public import P.GrowthBoundCondition_M23405
public import P.RadicalLeFourPowLargestPrimeFactor_M94392
public import P.FiniteSetArithmeticCondition_M19133

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1

open scoped Nat

def logarithmic_size_bound (K₀ B : ℕ) : ℕ := B + 1 + 2400 * ((K₀ + 1) * B ^ 3) ^ 2

def scaled_logarithmic_bound (K₀ a B : ℕ) : ℕ := B + 2 * ((K₀ + 1) * B ^ 3 * a ^ 2)

def finite_selection_bound (m k : ℕ) : ℕ := (1 + k * m) ^ k

def logarithmic_cardinality_bound (m k K₀ : ℕ) : ℕ :=
  (1 + finite_selection_bound m k) *
    ((K₀ + 1) ^ k * (finite_selection_bound m k * k ^ k) ^ (k + 1)) ^ k

def logarithmic_count_bound (k : ℕ) : ℕ := 4 ^ ((k + 1) * k)

def logarithmic_card_bound (m k K₀ : ℕ) : ℕ :=
  4 * logarithmic_cardinality_bound m k K₀ * logarithmic_count_bound k ^ 2 + 2 * k ^ k

def iterated_size_bound_1 (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range (m + 2), logarithmic_card_bound m k (K (k - 1))

def log_threshold_condition (N : ℕ → ℕ) : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N b.natAbs ≤ n →
    (n : ℝ) * Real.log n ≤ 6 * (log_parameter_integrality ((n ! : ℤ) + b).natAbs : ℝ)

def uniform_log_threshold (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N a b.natAbs ≤ n →
    n ≤ 8 * log_parameter_integrality ((a : ℤ) ^ n + b).natAbs

def log_growth_condition_2 (N : ℕ → ℕ) : Prop :=
  ∀ m n : ℕ, N m ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card → ∏ a ∈ s, a = n ! →
    ∃ a ∈ s, ∃ b ∈ s, a + m < b

def logarithmic_count_bound_2 (K : ℕ → ℕ) : Prop :=
  ∀ m k : ℕ, 2 ≤ k → ∀ D : Finset ℕ, D ⊆ Finset.range (m + 1) → D.card = k →
    ∀ x n : ℕ, 1 ≤ x → ∏ d ∈ D, (x + d) = n ! → n ≤ logarithmic_card_bound m k (K (k - 1))

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
