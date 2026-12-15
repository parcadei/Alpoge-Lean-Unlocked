module
public import P.FieldCompatibilityCondition_M34928
public import P.Jump_M35996
public import P.AbsoluteValueExtensionEstimate_M19627

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1

namespace field_isomorphism_condition_1

private theorem lift_of_iterated_jump_bound {G G' : ℕ → ℕ} (hG : Num_100 G) (hG' : ∀ b, (jump_1^[8] G) b ≤ G' b) :
    Lift (jump_1^[3] G) G' := by
  refine ⟨hG.prime_power_window_iterate_jump_1 3, fun b => ?_⟩
  have h4 : jump_1^[4] G = jump_1 (jump_1^[3] G) := Function.iterate_succ_apply' jump_1 3 G
  calc (jump_1^[3] G)^[99] b = (jump_1^[3] G)^[99 ^ 1] b := by rw [pow_one]
    _ ≤ jump_1 (jump_1^[3] G) b := (hG.prime_power_window_iterate_jump_1 3).iterate_pow_le_jump (by   norm_num) b
    _ = jump_1^[4] G b := by rw [h4]
    _ ≤ jump_1^[4 + 4] G b := hG.iterate_jump_le_add 4 4 b
    _ ≤ G' b := hG' b

end field_isomorphism_condition_1

theorem field_isomorphism_of_size : ∀ (h_arg_13578 : field_compatibility_condition_1), field_isomorphism_condition_1 := by
  intro size G hG hC G' hG'
  exact GeometricAuxiliaryHypotheses.number_field_polynomial_condition_of_lift (jump_1^[3] G) G' (field_isomorphism_condition_1.lift_of_iterated_jump_bound hG hG')
    (size G hG hC (jump_1^[3] G) fun _ => le_rfl)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
