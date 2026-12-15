import P.IsComputable_M56867
import P.PolynomialLiftingPrinciples_M69451

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

theorem minimal_polynomial_computation : computable_sequence_condition := by
  intro A hA G' hG'
  have exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction A := (hA.2.2.1 A fun _ => le_rfl).1.1
  refine w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.polynomial_lifting_principles.minpoly A G' ⟨hA.1, fun b => ?_⟩ exists_bihomogeneous_coordinates
  have h := hA.1.iterate_pow_le_jump (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG' b)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
