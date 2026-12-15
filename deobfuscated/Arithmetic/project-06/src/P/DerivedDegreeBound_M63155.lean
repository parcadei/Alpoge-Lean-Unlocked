import P.WeierstrassLevelStructure_M40062
import P.PolynomialSizeNonneg_M85779

namespace w_arith.AllDegreesForm_1
open w_arith.D

def derived_degree_bound (a N : ℕ) : ℕ := (auxiliary_degree_bound_2 a N 0 + 1) * (64 * (a + N + 2) ^ 8)
def ternary_function_degree_bound (a N : ℕ) : ℕ := 64 * (a + N + 2) ^ 8
def arithmetic_parameter_cutoff (a N : ℕ) : ℕ := (a + N + 2) ^ 24
def iteration_bound (a N : ℕ) : ℕ := (a + N + 2) ^ 24
def combined_degree_bound_3 (a N : ℕ) : ℕ := arithmetic_parameter_cutoff a N + iteration_bound a N
def natural_parameter_bound_2 (a N : ℕ) : ℕ := (a + N + 2) ^ 16
def combined_growth_bound_1 (B : ℕ → ℕ) (a N : ℕ) : ℕ := stable_lift_of_fibre_and_high derived_degree_bound ternary_function_degree_bound combined_degree_bound_3 natural_parameter_bound_2 B a N

end w_arith.AllDegreesForm_1
