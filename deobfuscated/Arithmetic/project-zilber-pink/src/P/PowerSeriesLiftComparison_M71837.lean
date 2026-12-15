import P.WeightedIrreducibilityBounds_M56581
import P.ThetaLevelHypotheses_M13720

set_option autoImplicit false
namespace PolynomialMethods.C
open finite_scale_index finite_scale_index.valuation_matrix_subring
theorem power_series_lift_comparison (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (lv : F.CanonicalHeights_1) (tendsto_diagonal_of_uniform : dedekind_ideal_property) (chart_coordinate_criterion : ad_invariance_of_arithmetic_invariance) : intermediate_field_continuity_condition_3 :=
  fun D _ _ _ _ _ _ _ _ _ _ _ _ _ is ⟨f, _, _, e0, e1, le⟩ => U.invariant_subspace_extension ch weighted_projectors_mul_inverse lv tendsto_diagonal_of_uniform (chart_coordinate_criterion D) is f e0 e1 le
end PolynomialMethods.C
