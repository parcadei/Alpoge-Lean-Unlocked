module
public import P.FieldCompatibilityCondition_M34928
public import P.FiniteTypeFieldCondition_M09392
public import P.EffectiveFormBoundMono_M80056
public import P.RestrictedJacobianDetNeZero_M92582
public import P.AbsoluteHeightConditionHolds_M93650

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1

namespace local_absolute_value_sequence_bound

private theorem lower_jump_iterates_le_upper_jump {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) :
    (jump_1^[3] G)^[99] b ≤ jump_1^[8] G b := by
  have h := (hG.prime_power_window_iterate_jump_1 3).iterate_pow_le_jump (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' jump_1 3 G] at h
  exact h.trans (hG.iterate_jump_le_add 4 4 b)

end local_absolute_value_sequence_bound

theorem field_condition_of_size_1 (size : field_compatibility_condition_1) : local_absolute_value_sequence_bound := by
  intro G hG h_loc_14243 G' hG'
  exact Field.absolute_value_lift_2 w_arith.V.FieldExtensionData.finite_type_field_condition Field.independent_specialization_holds Field.absolute_height_condition_holds_3 (jump_1^[3] G) G'
    ⟨hG.prime_power_window_iterate_jump_1 3, fun b => (local_absolute_value_sequence_bound.lower_jump_iterates_le_upper_jump hG b).trans (hG' b)⟩
    (size G hG h_loc_14243 _ fun _ => le_rfl)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
