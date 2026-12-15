import P.FieldCompatibilityCondition_M34928
import P.EffectiveBoundConditionHolds_M32890

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1

theorem field_compatibility_condition_holds : field_compatibility_condition_1 := fun G hG _ G' h => w_arith.VojtaEffective_1.effective_bound_condition_holds G G' ⟨hG, h⟩

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
