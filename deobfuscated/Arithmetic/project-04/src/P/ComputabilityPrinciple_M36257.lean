import P.IsComputable_M56867
import P.PolynomialLiftingPrinciples_M69451

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

theorem computability_principle : computable_family_condition_1 := by
  intro A hA G hG h_loc_21843 G' hG'
  have loc : Local_1 G := hA.2.2.1 G hG
  have level := AlgebraicComputation.adjoin_height_bounds.level G (jump_1 G) ⟨h_loc_21843, fun _ => le_rfl⟩ loc.2.2.1 loc.2.2.2.1
  exact AlgebraicComputation.adjoin_height_bounds.adjoin G (jump_1 G) G' ⟨h_loc_21843.jump_1, hG'⟩ level

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
