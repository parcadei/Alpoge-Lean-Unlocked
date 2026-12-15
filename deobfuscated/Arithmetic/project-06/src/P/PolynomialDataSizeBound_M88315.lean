import P.WeierstrassLevelStructure_M40062

namespace w_arith.Variants_1.IntegralVariants

def polynomial_data_size_bound (a N : ℕ) : ℕ :=
  N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) + N * (N + 1)

def arithmetic_parameter_bound_1 (a N : ℕ) : ℕ := 16 * (N + 1) ^ 2 * (a * N + 1) ^ 2

def size_weighted_quartic_bound (a N : ℕ) : ℕ := 16 * (polynomial_data_size_bound a N + 1) * (a * N + N + 2) ^ 4

def arithmetic_height_bound (a N : ℕ) : ℕ := 1000 * (a * N + 2) ^ 4

def arithmetic_parameter_cutoff (a N : ℕ) : ℕ := 2 * arithmetic_parameter_bound_1 a N * (64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 + arithmetic_parameter_bound_1 a N + 3)

def iteration_bound (a N : ℕ) : ℕ :=
  2 * (4 * a * N ^ 2 + 2) * (polynomial_data_size_bound a N * (a * N + N + a + 6) + 4 * a * N ^ 2 + 3)

def natural_parameter_bound_2 (a N : ℕ) : ℕ := 4 * (1 + 4 * a * N ^ 2 + 2 * polynomial_data_size_bound a N * (N + 1))

def auxiliary_nat_bound (a N : ℕ) : ℕ := arithmetic_parameter_cutoff a N + iteration_bound a N

def combined_growth_bound_1 (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  AllDegreesForm_1.stable_lift_of_fibre_and_high size_weighted_quartic_bound arithmetic_height_bound auxiliary_nat_bound natural_parameter_bound_2 B a N

def combined_growth_factorial_bound (B : ℕ → ℕ) (a N : ℕ) : ℕ := 9 * combined_growth_bound_1 B a N * (combined_growth_bound_1 B a N).factorial

def degree_bound_9 (B : ℕ → ℕ) (δ : ℕ) : ℕ := AllDegreesForm_1.diagonal_growth_bound_3 (combined_growth_bound_1 B) δ

end w_arith.Variants_1.IntegralVariants
