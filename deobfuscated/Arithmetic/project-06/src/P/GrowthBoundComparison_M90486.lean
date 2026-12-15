module
public import P.Bounded_M62184
public import P.ExistsValuationAdaptedCoordinates_M25699

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.four_term_bounds
open w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

def size_function_condition (size : ℕ → ℕ) : Prop :=
  ∀ (exists_integral_lift_of_integer : ℕ → ℕ) (intertwining_operator_comparison : ℕ → ℕ → ℕ), effective_height_condition_1 exists_integral_lift_of_integer intertwining_operator_comparison → ∀ (d : ℕ) (G : ℕ → ℕ), (∀ b, exists_integral_lift_of_integer (size b) ≤ G b) →
    uniform_arithmetic_bounds_1 d G fun b m => 2 * comparison_size_bound size intertwining_operator_comparison b m

theorem growth_bound_comparison {exists_integral_lift_of_integer size G : ℕ → ℕ} {intertwining_operator_comparison : ℕ → ℕ → ℕ} (hV : effective_height_condition_1 exists_integral_lift_of_integer intertwining_operator_comparison) (hF : size_function_condition size)
    (hS : uniform_growth_estimate) (hG : Monotone G) (h₅ : ∀ b, 100 * (b + 1) ^ 5 ≤ G b) (hk : ∀ b, exists_integral_lift_of_integer (size b) ≤ G b)
    (hD : is_number_ring_bound G) (int_109 : growth_function_condition_1 G) (hH : prime_ideal_growth_condition G) (hA : growth_majorant_condition G) (hP : complement_jacobian_log_estimate)
    (hX : tensor_value_fixed_by_lift) (hM : shadow_and_coordinate_bounds_mono) (d n : ℕ) :
    AbcStatement_1.SharpInequalityAt_1 d (1 / (n + 1)) (iterated_degree_bound_2 G (fun b m => 2 * comparison_size_bound size intertwining_operator_comparison b m) d n) :=
  hS d G _ hG h₅ hD int_109 hH hA (hF exists_integral_lift_of_integer intertwining_operator_comparison hV d G hk) hP hX hM n

end w_arith.exists_symplectic_action_with_shift.four_term_bounds
