module
public import P.GrowthBoundComparison_M90486
public import P.ExistsValuationAdaptedCoordinates_M25699

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1

def finite_dimension_bound (d : ℕ) : ℕ := 6 * d * d.factorial ^ 2

def iterated_growth_bound (d : ℕ) : ℕ := (finite_dimension_bound d + 1) ^ d

def finite_degree_bound_1 (d : ℕ) : ℕ := 2 * (d + 2 * finite_dimension_bound d + 2 * d + d * d + 1 + 3 * iterated_growth_bound d)

def archimedean_matrix_height (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) * (2 + 2 * finite_degree_bound_1 b + iterated_growth_bound b) + finite_degree_bound_1 b + iterated_growth_bound b + 2 * b

def tower_1 : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ tower_1 k

def symplectic_reduction_bound (b : ℕ) : ℕ := tower_1 (b + 16)

def tower_parameter (exists_integral_lift_of_integer : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (exists_integral_lift_of_integer (archimedean_matrix_height i) + symplectic_reduction_bound i + 100 * (i + 1) ^ 5)

def iterated_comparison_bound (G : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => intertwining_operator_comparison (G b) (2 * iterated_comparison_bound G intertwining_operator_comparison s (G^[4] b)) + 4 * iterated_comparison_bound G intertwining_operator_comparison s (G^[4] b) + 2 * G (G b)

def operator_comparison_bound (G : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := iterated_comparison_bound G intertwining_operator_comparison d (d + 2 * n + 5)

def finite_set_comparison_bound (exists_integral_lift_of_integer : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  operator_comparison_bound (tower_parameter exists_integral_lift_of_integer) (fun b m => 2 * w_arith.exists_symplectic_action_with_shift.four_term_bounds.comparison_size_bound archimedean_matrix_height intertwining_operator_comparison b m) d n

open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 in
def finite_set_bound_condition_1 : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    is_number_ring_bound G → growth_function_condition_1 G → prime_ideal_growth_condition G → growth_majorant_condition G → uniform_arithmetic_bounds_1 d G intertwining_operator_comparison → complement_jacobian_log_estimate → tensor_value_fixed_by_lift →
    ∀ n : ℕ, AbcStatement_1.SharpInequalityAt_1 d (1 / (n + 1)) (operator_comparison_bound G intertwining_operator_comparison d n)

def UniformSectionFrameBounds (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

end w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1
