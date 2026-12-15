import P.IsComputable_M56867
import P.PolynomialLiftingPrinciples_M69451

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds exponential_integrability_inequality

theorem computable_construction : effective_construction_condition_1 := by
  intro A hA
  have h₀ : Num_100 A := hA.1
  have exists_ring_realization_of_stabilizer : quot_of_size_height_bound A^[99 ^ 0] := (hA.2.2.1 _ fun _ => le_rfl).1.2.2.1
  have ke : StableLiftFamily A^[99 ^ 1] exists_bounded_height_kernel_vector :=
    h₀.stable_lift_family_succ 0 fun _ h => w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.polynomial_lifting_principles.kernel _ _ h exists_ring_realization_of_stabilizer
  have eval_append_rename_right : StableLiftFamily A^[99 ^ 2] field_descent_hypothesis_1 :=
    h₀.stable_lift_family_succ 1 fun _ h => w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.polynomial_lifting_principles.relative _ _ h (ke.at h₀ 1)
  exact eval_append_rename_right.next h₀

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
