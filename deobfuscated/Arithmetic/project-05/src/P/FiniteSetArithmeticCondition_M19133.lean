module
public import P.ModifyIdeal_M58571

@[expose] public section

namespace w_arith.FiniteIndexFilters

open AbcStatement_1 Corollaries_1

def finite_set_arithmetic_condition : Prop :=
  ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card →
    ∏ a ∈ s, a = Nat.factorial n → ∃ a ∈ s, ∃ b ∈ s, a + m < b

def finite_set_condition_17 : Prop := finite_polynomial_factorial_solutions → finite_set_arithmetic_condition

end w_arith.FiniteIndexFilters
