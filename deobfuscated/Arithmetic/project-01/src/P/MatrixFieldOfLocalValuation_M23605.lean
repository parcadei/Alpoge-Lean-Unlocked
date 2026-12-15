import P.RadicalModuleHypotheses_M20782
import P.PolynomialExpressionBoundMapOfMonomial_M80547
set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties_1
theorem matrix_field_of_local_valuation : adjoint_quadratic_local_valuation_hypothesis → matrix_annihilator_diagonal_nilpotent_split := fun combine_algebra_blocks s N _ k _ _ F Y _ hY => by
  obtain ⟨g, y, Z, int_109, cm, e⟩ := IntegralExtensionTheory.split Y
  have h0 : transform_matrix_polynomial (Matrix.diagonal y + Z) (matrix_action_on_polynomial g.val F) = 0 := by
    rw [(combine_algebra_blocks s N k F).2.2.2.2.2.2.2.1, ← e, hY, matrix_action_on_polynomial, map_zero]
  have := IntegralExtensionTheory.both y Z int_109 cm (matrix_action_on_polynomial g.val F) h0
  exact ⟨g, y, Z, int_109, e, this⟩
end ProjectiveVarieties_1
