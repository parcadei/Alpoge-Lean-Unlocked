import P.IsComputable_M56867
import P.PolynomialLiftingPrinciples_M69451

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

theorem effective_construction : recursive_coding_condition := by
  intro A hA G hG
  obtain ⟨hA₀, -, hloc, -⟩ := hA
  have hI := (hloc A fun _ => le_rfl).1
  refine w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.polynomial_lifting_principles.transfer A G ⟨hA₀, fun b => ?_⟩ hI.1 hI.2.2.2.2.2.2.1
  have h := hA₀.iterate_pow_le_jump (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG b)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
