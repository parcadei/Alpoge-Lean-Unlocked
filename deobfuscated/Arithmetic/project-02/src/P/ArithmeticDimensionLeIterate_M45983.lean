import P.StableLiftOfDegreeHeightBounds_M86467
import P.AckermannPrimePowerWindow_M90424
import P.CollapseDualNumbers_M51621

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

theorem arithmetic_dimension_le_iterate (g : ℕ) : number_field_polynomial_2.arithmetic_dimension_bound g ≤ (ack 4)^[5] g := by
  refine (tower_le_ack 5 _).trans ?_
  have exists_auxiliary_scale : ∀ f : ℕ → ℕ, Monotone f → (∀ x, 4 * 2 ^ x ≤ f x) → f (5 + 10 ^ 8 * (g + 1) ^ 3) ≤ f^[5] g := by
    intro f hf h
    have lt : ∀ x, 4 * (x + 1) ≤ f x := fun x => (Nat.mul_le_mul_left 4 Nat.lt_two_pow_self).trans (h x)
    refine hf (show _ ≤ f (f (f (f g))) from le_trans ?_ (h _))
    have h₁ := lt g
    have h₂ := lt (f g)
    have h₃ := lt (f (f g))
    have a : (g + 1) ^ 3 ≤ (2 ^ g) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self 3
    have b : 2 ^ (g * 3 + 27) ≤ 2 ^ f (f (f g)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have c : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ g.succ_pos
    rw [pow_add, pow_mul] at b
    nlinarith
  exact exists_auxiliary_scale _ (ack_mono_right 4) four_mul_two_pow_le_ack

theorem absolute_value_bound_of_polynomial_condition (e : residue_model_polynomial_vector_condition.ModelLiftingPrinciples) (p : Cone.ModelLiftingPrinciples) (frames : number_field_polynomial_2.dual_number_arithmetic_polynomial_condition) :
    function_field_height_of_differential_exactness fun s => ack 18 (s + 5) :=
  stable_lift_of_degree_height_bounds e p ackermann_prime_power_window arithmetic_dimension_le_iterate frames.1 _ fun g =>
    ((ackermann_prime_power_window.iterate_jump_le_add 10 1 g).trans (iterated_jump_le_ack g)).trans (ack_mono_left _ (by norm_num))

end w_arith.PolynomialLinearAlgebra_1.Cone
