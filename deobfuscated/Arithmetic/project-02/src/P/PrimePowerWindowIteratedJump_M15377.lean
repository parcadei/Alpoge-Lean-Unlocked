import P.StableLiftOfDegreeHeightBounds_M86467
import P.ModelLiftingPrinciples_M74950
import P.ModelLiftingPrinciples_M98665
import P.ComputabilityPrinciple_M64258
import P.EffectiveFormBombieriLangHeight_M29224

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1

theorem iterate_jump_ack_eq : (jump_1^[20] fun b => ack (4 * b + 21) (b + 5)) = jump_1^[10] field_computation_bound := by
  rw [field_computation_bound, ← Function.iterate_add_apply]

theorem prime_power_window_iterated_jump : Num_100 (jump_1^[20] fun b => ack (4 * b + 21) (b + 5)) := by
  rw [iterate_jump_ack_eq]
  exact computability_principle_1.1.prime_power_window_iterate_jump_1 10

theorem computable_iterated_ackermann_jump : Computable (jump_1^[20] fun b => ack (4 * b + 21) (b + 5)) := by
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (jump_1^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact effective_form_bombieri_lang_height _ ih
  rw [iterate_jump_ack_eq]
  exact all _ computability_principle_1.2.1 10

theorem stable_lift_iterated_ackermann_jump : StableLiftFamily (jump_1^[20] fun b => ack (4 * b + 21) (b + 5)) function_field_height_of_differential_exactness := by
  rw [iterate_jump_ack_eq]
  exact stable_lift_of_degree_height_bounds residue_model_polynomial_vector_condition.model_lifting_principles_1 model_lifting_principles_1 computability_principle_1.1 (fun _ => le_rfl)
    (computability_principle_1.2.2 _ fun _ => le_rfl).all.1

end w_arith.PolynomialLinearAlgebra_1.Cone
