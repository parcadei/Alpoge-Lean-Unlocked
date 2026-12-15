import P.ExistsExponentialCountingParameters_M64142
import P.Count_M00233
import P.FilterTopologyCondition_M86483

set_option autoImplicit false
namespace finite_scale_index.analytic_on_complex_ball.P
variable (cn : smooth_continuity_condition_2) (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (hc : Lie.bounded_convex_lie_chart_laws) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (lv : F.CanonicalHeights_1)
include cn ch weighted_projectors_mul_inverse hc matrix_reduction_of_auxiliary_bounds lv
theorem closed_projective_embedding : ClosedProjectiveEmbedding := projective_bound_of_coeff_le ⟨cn, ch, weighted_projectors_mul_inverse, hc, matrix_reduction_of_auxiliary_bounds, lv⟩
theorem number_field_filter_condition : complex_intermediate_field_bound.topological_filter_condition := exists_local_orthogonal_decomposition ⟨cn, ch, weighted_projectors_mul_inverse, hc, matrix_reduction_of_auxiliary_bounds, lv⟩
theorem analytic_matrix_bound : eventually_exists_automorphic_matrix := analytic_matrix_condition_18 ⟨cn, ch, weighted_projectors_mul_inverse, hc, matrix_reduction_of_auxiliary_bounds, lv⟩
end finite_scale_index.analytic_on_complex_ball.P
