import P.IsComputable_M56867
import P.PolynomialLiftingPrinciples_M69451

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1

theorem computability_property_6 : computable_map_condition_1 := by
  intro A hA G' hG'
  exact w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.polynomial_lifting_principles.global_valuation_condition_holds_1 A G'
    ⟨hA.1, fun b => (hA.1.iterate_pow_le_jump (i := 1) (by norm_num) b).trans (hG' b)⟩

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
