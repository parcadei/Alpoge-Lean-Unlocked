module
public import P.Tower_M73460

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1

def cardinality_bound_1 (k b : ℕ) : ℕ := (fun x => 2 ^ x)^[k] (b + 1)

def cardinality_bound_at_three (b : ℕ) : ℕ := cardinality_bound_1 3 b
def finite_height_bound (b : ℕ) : ℕ := cardinality_bound_1 8 b
def iteration_cutoff (b : ℕ) : ℕ := cardinality_bound_1 60 b
def cardinality_bound_at_four (b : ℕ) : ℕ := cardinality_bound_1 4 b

def integral_lift_bound (exists_integral_lift_of_integer : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (exists_integral_lift_of_integer (archimedean_matrix_height i) + iteration_cutoff i + cardinality_bound_at_four i + symplectic_reduction_bound i + 100 * (i + 1) ^ 5)

def finite_enumeration_bound (exists_integral_lift_of_integer : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  operator_comparison_bound (integral_lift_bound exists_integral_lift_of_integer) (fun b m => 2 * w_arith.exists_symplectic_action_with_shift.four_term_bounds.comparison_size_bound archimedean_matrix_height intertwining_operator_comparison b m) d n

end w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1
