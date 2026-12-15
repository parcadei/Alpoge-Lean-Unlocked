import P.FieldRangeLeOfRatiosGenerate_M86899
import P.ExistsPolynomialLiftWithSupport_M95246

set_option autoImplicit false
namespace UniformPoints_1.FilteredSubspaces
theorem grw (wd : SmoothHypersurfaces_1.EffectiveForm_1.dedekind_arithmetic_condition_11) (sz : SmoothHypersurfaces_1.EffectiveForm_1.Sized_1) : UniformPoints_1.eventual_polynomial_data_of_algebraicity := by
  intro L _ _ ι _ y t
  exact ⟨fun _ _ _ s _ _ l e => ⟨val wd s.injective l e, valuation_eval_degree_bound wd s.injective l e, hypersurface_bound_of_jacobian wd s.injective l e, coordinate_derivative_of_simple_root wd s.injective l e⟩, eventually_parametric_polynomial_data wd sz⟩
end UniformPoints_1.FilteredSubspaces
