module
public import P.FieldCompatibilityCondition_M34928
public import P.CoeffNormSumRename_M81183
public import P.Jump_M35996

public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1

theorem field_structure_criterion_1 : field_element_condition_1 := by
  intro G hG _ G' hG'
  refine GeometricAuxiliaryHypotheses.number_field_polynomial_condition_holds_1 (jump_1^[7] G) G' ⟨hG.prime_power_window_iterate_jump_1 7, fun b => ?_⟩
  have h := (hG.prime_power_window_iterate_jump_1 7).iterate_pow_le_jump (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' jump_1 7 G] at h
  exact h.trans (hG' b)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
