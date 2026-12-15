import P.PairedRepresentationBounds_M36061
import P.IdempotentGlueMul_M58693
import P.CompatibleLevelOperators_M06135
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open SiegelGeometry
theorem special_linear_dimension_bound : paired_rep_number_field_matrix_condition := fun g R₀ hR hg => by
  have := N.residue_error_bound_pos g
  refine ⟨1 / N.dist_le_of_rare_residue_error g, ?_, by positivity, fun τ h => (N.exists_reduced_representative τ h).imp fun _ => N.reduced_of_matrix_condition⟩
  rw [one_div, inv_inv]
  exact_mod_cast (Nat.le_mul_of_pos_left _ (by norm_num)).trans (PolynomialMatrix_4.G.reduced_period_matrix_mono hR hg)
end is_admissible_matrix.PointedDifferentialAlgebra
