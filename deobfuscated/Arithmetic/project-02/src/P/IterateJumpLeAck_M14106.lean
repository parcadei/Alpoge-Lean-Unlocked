import P.Value_M02877
import P.DiscriminantErrorAbsorption_M00055
import P.AbsoluteValueAckermannBound_M13897

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
open V V.EffectiveForm_1 CartierDivisor residue_model_polynomial_vector_condition

theorem stable_lift_of_submodule_descent (prime_power_window_iterate_jump_1 : sharp_mordell_bound_of_prime_power_window) (submodule_descent : SubmoduleDescent) : StableLiftFamily (jump_1^[13] (ack 4)^[5]) iteration_growth_condition := by
  have h := ackermann_prime_power_window.prime_power_window_iterate_jump_1 10
  have height := Cone.stable_lift_of_degree_height_bounds residue_model_polynomial_vector_condition.model_lifting_principles_1 Cone.model_lifting_principles_1 ackermann_prime_power_window Cone.arithmetic_dimension_le_iterate
    number_field_polynomial_2.arithmetic_polynomial_principle.1 _ fun _ => le_rfl
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[13] G = f (f (f (f^[10] G))) := fun _ _ => rfl
  rw [three]
  generalize jump_1^[10] (ack 4)^[5] = G at h height
  exact fun _ le => iteration_growth_of_lift DenseRationalPlaceSystem.absolute_value_condition_6 submodule_descent
    ⟨h.jump_1.jump_1, fun s => (h.jump_1.jump_1.iterate_pow_le_jump (i := 1) (by norm_num) s).trans (le s)⟩ (prime_power_window_iterate_jump_1 G h height)

theorem iterate_jump_le_ack_1 (s : ℕ) : jump_1^[14] (ack 4)^[5] s ≤ ack 19 (s + 5) := by
  rw [Nat.add_comm]
  exact (iterate_jump_le_ack (fun _ => le_rfl) 14 s).trans (iterate_ack_le_succ 18 5 s)

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
