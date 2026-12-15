import P.ArithmeticAction_M05916
import P.TraceSpanOfPairedScalars_M70531
set_option autoImplicit false

namespace SmoothHypersurfaces_1
theorem uniform_test_bounds : UniformTestBounds := fun _ _ _ _ _ _ _ T δ => differential_independence_3.prime_specialization_of_uniformizer T δ
end SmoothHypersurfaces_1
