module
public import P.PrimeFamilyStep_M66058

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open Filter Topology

def topological_bound_condition (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∃ L : ℝ, Tendsto (prime_sum_bound_2 A) atTop (𝓝 L) ∧
    ∀ j N : ℕ, prime_iteration_bound c a j ≤ N → |prime_sum_bound_2 A N - L| ≤ 1 / ((j : ℝ) + 1)

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
