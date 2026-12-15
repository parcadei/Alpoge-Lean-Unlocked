module
public import P.FieldCompatibilityCondition_M34928
import P.EffectiveCosetConditionHolds_M21469

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1

theorem field_auxiliary_criterion : field_tower_compatibility_condition := by
  intro G hG _ G' hG'
  refine effective_coset_condition_holds G G' ⟨hG, fun b => ?_⟩
  have h₁ : G^[99 ^ 1] b ≤ jump_1 G b := hG.iterate_pow_le_jump (by norm_num) b
  rw [pow_one] at h₁
  exact h₁.trans ((hG.iterate_jump_le_add 1 7 b).trans (hG' b))

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
