module
public import P.EtaleSolution_M71087
public import P.ExistsAlgClosedValuationExtension_M66040

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1

def growth_bound_condition (K : ℕ → ℕ) : Prop := ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)

def uniform_table_bound (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ q t : ℕ, 3 ≤ q → w_arith.ridout_form_condition.prime_ideal_bound_condition_2 1 q (1 / ((t : ℝ) + 1)) (T q t)

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
