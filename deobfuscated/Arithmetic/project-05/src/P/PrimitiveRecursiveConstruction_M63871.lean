import P.JumpComputabilityCondition_M54538

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveHeightBounds

theorem primitive_recursive_construction : jump_computability_condition := by
  unfold jump_computability_condition
  have h : field_computation_bound_1 = fun g => ack 13 (g + 5) := rfl
  rw [h]
  exact computable₂_ack.comp (Computable.const 13)
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
