import P.FieldCompatibilityCondition_M34928
import P.EffectiveFaltingsCosetBoundHolds_M40077

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1

theorem field_condition_5 : field_extension_compatibility_condition := by
  intro G hG hc G' h
  exact w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.effective_faltings_coset_bound_holds_1 G G' ⟨hG, h⟩ hc

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
