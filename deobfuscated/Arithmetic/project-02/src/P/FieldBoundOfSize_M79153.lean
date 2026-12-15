module
public import P.FieldCompatibilityCondition_M34928
public import P.AbsoluteValueExtensionEstimate_M19627
public import P.AbsoluteValueIntCastLe_M80821

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1

theorem field_bound_of_size (size : field_compatibility_condition_1) : field_relation_condition := by
  intro G hG hC G' hG'
  have h3 : Num_100 (jump_1^[3] G) := hG.prime_power_window_iterate_jump_1 3
  have h4 : Num_100 (jump_1^[4] G) := hG.prime_power_window_iterate_jump_1 4
  have house_zero_2 : GeometricAuxiliaryHypotheses.multiindex_polynomial_bound (jump_1^[4] G) := by
    refine GeometricAuxiliaryHypotheses.number_field_polynomial_condition_of_lift _ _ ⟨h3, fun b => ?_⟩ (size G hG hC _ fun _ => le_rfl)
    have := h3.iterate_pow_le_jump (i := 1) (by norm_num) b
    rw [pow_one, ← Function.iterate_succ_apply' jump_1] at this
    exact this
  refine GeometricAuxiliaryHypotheses.polynomial_integrality_of_lift_and_bound _ _ ⟨h4, fun b => ?_⟩ house_zero_2
  have := h4.iterate_pow_le_jump (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' jump_1] at this
  exact this.trans ((hG.iterate_jump_le_add 5 3 b).trans (hG' b))

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
