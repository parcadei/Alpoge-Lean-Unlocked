module
public import P.NumberFieldExtensionHypothesis_M04836

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep
open MvPolynomial

namespace PolynomialResultant

theorem aeval_matrix_det {τ ν L : Type} [Fintype ν] [DecidableEq ν] [CommRing L] (w : τ → L)
    (p : ν → ν → MvPolynomial τ ℤ) :
    aeval w (Matrix.of p).det = (Matrix.of fun i j => aeval w (p i j)).det := by
  rw [AlgHom.map_det]
  rfl

end PolynomialResultant

theorem number_field_embedding_condition_holds_2 : jacobian_det_ne_zero_of_specialises := by
  intro σ ν K F _ _ _ _ _ ρ x' x hx dif_105 h0
  apply dif_105
  rw [← PolynomialResultant.aeval_matrix_det] at h0 ⊢
  exact hx _ h0

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep
