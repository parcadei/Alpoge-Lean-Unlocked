import P.PolynomialSizeBounds_M82975
import P.LocalizationRelationOfWeightedSumEqZer_M66629
set_option autoImplicit false

namespace SmoothHypersurfaces_1
theorem integral_zero_set_bounds : IntegralZeroSetBounds := fun K L ι κ _ _ _ _ _ _ _ _ x T top => analytic_section_polynomial_bound.exists_common_denominator_of_algebraic K L ι κ x T top
end SmoothHypersurfaces_1
