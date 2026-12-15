module
public import P.ModifyIdeal_M58571

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1

def consecutive_product_radical_bound (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (n : ℝ) ^ ((k : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
      (c k j : ℝ) * (naturalRadical_1 (∏ m ∈ Finset.Ioc n (n + k), m) : ℝ)

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
