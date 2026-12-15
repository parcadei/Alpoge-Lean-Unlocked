module
public import P.FieldCompatibilityCondition_M34928
public import P.LogHeightIntLeOfAbsLe_M59062
public import P.Jump_M35996
public import P.LogHeightCoeffBound_M90854

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1

theorem field_criterion_2 : field_compatibility_condition := by
  intro G hG _ H hH
  have hK : Num_100 (jump_1^[7] G) := hG.prime_power_window_iterate_jump_1 7
  have hM : Lift (jump_1^[7] G) (jump_1^[7] G)^[99] := ⟨hK, fun _ => le_rfl⟩
  refine w_arith.V.Bounded_1.ExplicitInequalities_1.number_field_extension_condition_holds_13 _ H ⟨hK.iterate (by norm_num), fun b => ?_⟩ (effective_faltings_coset_bound_holds _ _ hM)
  rw [← Function.iterate_mul]
  refine (hK.iterate_pow_le_jump (i := 2) (by norm_num) b).trans ?_
  have h_loc_9582 : jump_1^[8] G b = jump_1 (jump_1^[7] G) b := by rw [Function.iterate_succ_apply']
  exact h_loc_9582 ▸ hH b

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
