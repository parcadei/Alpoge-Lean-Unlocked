import P.IterateGrowthBounds_M33989
import P.SingletonHeightBoundIff_M29226

set_option autoImplicit false
namespace UniformPoints_1.FiniteValuationFamilies.W

theorem uniform_points_principle : UniformPoints_1.W.iterate_growth_valuation_restriction_condition := by
  unfold UniformPoints_1.W.iterate_growth_valuation_restriction_condition UniformBounds_1.lie_valuation_induction
  intro k K _ _ _ _ ι κ _ _ z x c c'
  exact ⟨height_control_of_range_subset z x, fun h => ⟨height_control_mono h, height_control_singleton h, fun μ _ w hw => height_control_trans h hw⟩, height_control_finset_products, fun a b ha hb => height_control_mul_and_div ha hb⟩

end UniformPoints_1.FiniteValuationFamilies.W
