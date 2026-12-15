import P.PolynomialSizeBounds_M82975
import P.TendstoOfFlatValuationTransfer_M94679
set_option autoImplicit false

namespace SmoothHypersurfaces_1
theorem integral_of_height_one : polynomial_size_local_condition → dedekind_extension_property := fun _ _ _ _ _ h => ⟨prime_finset_condition_6.tendsto_of_flat_valuation_transfer h, fun N _ k => prime_finset_condition_6.exists_rescaled_parameter_bounds h N k⟩
end SmoothHypersurfaces_1
