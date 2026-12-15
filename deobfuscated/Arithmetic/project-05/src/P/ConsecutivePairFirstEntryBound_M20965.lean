module
public import P.GrowthBoundCondition_M23405
public import P.PrimeBound_M29757

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1

def uniform_threshold (K : ℕ → ℕ) : ℕ := (K 9 + 1) ^ 14

def consecutive_pair_first_entry_bound (B : ℕ) : Prop :=
  ∀ n m : ℕ, is_positive_squarefull n → compatible_with_subfield 3 m → (m = n + 1 ∨ n = m + 1) → n ≤ B

def consecutive_pair_bound_of_polynomial_estimate : Prop :=
  ∀ K : ℕ, polynomial_estimate_condition (1 / 10) K → consecutive_pair_first_entry_bound ((K + 1) ^ 14)

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
