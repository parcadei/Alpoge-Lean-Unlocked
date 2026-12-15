import P.DistLeOfRareResidueError_M28969
import P.HeightBoundOfArithmeticBound_M92387
import P.ContDiffAtComplexLinearApply_M73811
set_option autoImplicit false
namespace finite_scale_index.R
theorem number_field_valuation_bound_holds_2 : galois_level_intertwining_congruence := fun _ _ _ h _ h' => (L.operator_relations_of_anticommutation h h').imp fun _ a => a.2
theorem matrix_reduction_of_height_bounds (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.TypeARootRelations) (det_102 : SiegelGeometry.obs_100) : valuation_reduction_principle := dist_le_of_rare_residue_error pow_100 exists_square_decomposition_of_quartic mul_vec_eq_zero_of_det_ne_zero det_102 number_field_valuation_bound_holds_2
end finite_scale_index.R
