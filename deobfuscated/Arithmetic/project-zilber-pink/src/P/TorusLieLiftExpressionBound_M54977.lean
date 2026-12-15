import P.SquareCornerBounds_M28939
import P.EtaleSolution_M85226
set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.L
open SiegelGeometry is_admissible_matrix
open PolynomialMatrix_4 (E)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht TorusCoordinateRealization arithmetic_lie_lift)
def torus_lie_lift_expression_bound : Prop := ∀ g M, Ari_100 7 g M → ∀ r R, rep_top_eq_smul g r M R → ∀ (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y, TorusCoordinateRealization M T k y →
  ∃ N : ℕ, PolynomialExpressionBound (arithmetic_lie_lift ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
end differentiable_function_integral_estimate.L
