module
public import P.ConsecutiveProductRadicalBound_M88652

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

def recursive_parameter_bound_2 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := 3 ^ (d * T (d + 1) j * (1 + H))

def iterated_bound (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  recursive_parameter_bound_2 T k (Nat.factorial (k + 1)) j + 1

def indexed_growth_bound (c : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ := c k (2 * j + 1) ^ 2 * (k + 1) ^ (2 * k)

def iterated_index_bound_1 (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  indexed_growth_bound (iterated_bound T) k j

def scaled_recursive_bound (R : ℕ → ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := (d + 1) * H * R d H j

def height_iteration_bound_1 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := scaled_recursive_bound (recursive_parameter_bound_2 T) d H j

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
