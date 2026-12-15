module
public import Mathlib

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1

def matrix_size_bound_3 (b : ℕ) : ℕ := 3 * (b + 1) ^ 2 + 1

def number_field_extension_degree_bound (b : ℕ) : ℕ := 32 * (b + 2) ^ 2

def matrix_size_bound_6 (b : ℕ) : ℕ := 27 * matrix_size_bound_3 b * b ^ 2 * number_field_extension_degree_bound b

def four_mul_succ_pow_four (b : ℕ) : ℕ := 4 * (b + 1) ^ 4

def base_size_bound (b : ℕ) : ℕ := 4 * (b + 1) ^ 4

def complexity_bound (b : ℕ) : ℕ := b * ((2 * matrix_size_bound_6 b + number_field_extension_degree_bound b + b + 3) * four_mul_succ_pow_four b + 2)

def coordinate_growth_bound (b : ℕ) : ℕ := 2 ^ complexity_bound b * b * (complexity_bound b + number_field_extension_degree_bound b) + number_field_extension_degree_bound b

def two_pow_complexity_bound_add_one (b : ℕ) : ℕ := 2 ^ complexity_bound b + 1

def polynomial_index_bound_7 (polynomial_index_type_3 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := polynomial_index_type_3 b (two_pow_complexity_bound_add_one b) * (4 * coordinate_growth_bound b + 1)

def coordinate_growth_plus_polynomial_index_bound (polynomial_index_type_3 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := coordinate_growth_bound b + polynomial_index_bound_7 polynomial_index_type_3 b

def auxiliary_index_bound (polynomial_index_type_3 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  coordinate_growth_plus_polynomial_index_bound polynomial_index_type_3 b + 2 ^ (complexity_bound b + 1) + matrix_size_bound_6 b + 4 * coordinate_growth_bound b + b + 2 * four_mul_succ_pow_four b + 1

def exponent_threshold (polynomial_index_type_3 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := 3 * b * (2 * coordinate_growth_plus_polynomial_index_bound polynomial_index_type_3 b + 1) ^ b

def combined_degree_bound_2 (b A l D₀ W : ℕ) : ℕ :=
  (b + 2) ^ ((b + 3) * (l + 2)) * (6 * b * (2 * A + 1) ^ b + 1) * (l + D₀ + W + A + b + 2) ^ 2

def iterated_index_bound_2 (polynomial_index_type_3 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  b + two_pow_complexity_bound_add_one b + 4 * coordinate_growth_bound b + auxiliary_index_bound polynomial_index_type_3 b + (4 * b + 2 + 3 * exponent_threshold polynomial_index_type_3 b) +
    combined_degree_bound_2 b (coordinate_growth_plus_polynomial_index_bound polynomial_index_type_3 b) (complexity_bound b) (matrix_size_bound_6 b) (coordinate_growth_bound b)

def diagonal_growth_bound_2 (polynomial_index_type_3 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  iterated_index_bound_2 polynomial_index_type_3 b + base_size_bound b + 2 * coordinate_growth_plus_polynomial_index_bound polynomial_index_type_3 b + 2 * (matrix_size_bound_6 b + coordinate_growth_bound b + coordinate_growth_plus_polynomial_index_bound polynomial_index_type_3 b * b ^ 2) + 1

end w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1
