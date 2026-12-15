import P.ExistsCountableCompatibleExtension_M14607
import P.AlgebraicOfMaximalIndependence_M27899

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.AnalyticLieAlgebra
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem valuation_comparison_of_representation (c0 : SiegelGeometry.holds_for_admissible_forms.uniformized_torsion_subgroup) (K : Subfield ℂ) : combined_directional_data K := by
  intro κ _ N x j hind halg
  exact is_admissible_matrix.BinaryPolynomial_1.ProjectiveVarieties_1.exists_differential_polynomial_relation (a := fun i => x (j i)) c0 x j (fun _ => rfl) hind
    (is_admissible_matrix.BinaryPolynomial_1.ProjectiveVarieties_1.algebraic_of_maximal_independence hind x fun k h => (hind.option_iff_transcendental (x k)).1 h (halg k))

theorem analytic_matrix_of_differential : ValuationGrowthHypotheses → ComplexMatrixIdentities → AdmissibleMatrixHypotheses → ComplexMatrixHypotheses → differential_coordinate_value → is_admissible_matrix.analytic_coordinate_differentiability_condition → is_admissible_matrix.analytic_chart_derivative_condition :=
  fun G L K B _ _ => analytic_matrix_of_complex_data (valuation_comparison_of_representation G.c0 _) L K B

end is_admissible_matrix.AnalyticLieAlgebra
