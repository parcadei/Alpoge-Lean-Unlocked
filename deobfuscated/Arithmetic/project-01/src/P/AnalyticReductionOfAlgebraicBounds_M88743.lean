import P.WeightedIrreducibilityBounds_M55354
import P.ExistsDualCoordinateExpansion_M37859
set_option autoImplicit false

namespace UniformPoints_1.FiniteCoordinates_1
theorem analytic_reduction_of_algebraic_bounds : UniformPoints_1.finite_comparison_of_smooth_adjoin := fun _ _ _ _ _ _ _ _ _ _ z _ f _ _ ξ top cont_diff_at_smul_fderiv_apply q hq =>
  have := cont_diff_at_smul_fderiv_apply.formallySmooth
  tangent_1 ξ top z f.tb q fun _ m => hq m
end UniformPoints_1.FiniteCoordinates_1
