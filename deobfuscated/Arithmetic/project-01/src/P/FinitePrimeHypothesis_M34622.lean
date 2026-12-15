import P.FieldValuedPointCoordinateCondition_M08415
import P.ConjugateTorusForms_M84160

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 w_arith.AllDegreesForm_1

def finite_prime_hypothesis : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ), WittExponentialCoefficients p c → ∃ π : ∀ N : ℝ, Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) dep →ₗ[Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p] height_parameter_space p dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) N,
    PolynomialQuotientPresentation p dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) π (integer_weight_polynomial p dep c (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) ∧
      ∀ y : ι → witt_vector_ring p, weighted_filtration_image_after_mul π (residue_character dep c (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) y) y

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
