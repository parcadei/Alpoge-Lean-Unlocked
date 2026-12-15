import P.JumpComputabilityCondition_M54538

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.E w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

theorem nat_computability_property : effective_coding_condition := by
  intro b
  have h := (iterate_jump_le_ack base_bound_le_ack_iterate 8 b).trans (iterate_ack_le_succ 12 5 b)
  rw [field_computation_bound_1, Nat.add_comm b 5]
  exact h

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
