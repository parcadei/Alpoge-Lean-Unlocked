import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsInvertibleMatrixOfComposition_M69752

set_option autoImplicit false
namespace ProjectiveVarieties_1

theorem integral_bound_of_reduction_atlas : ReductionAndAtlasHypotheses → integrally_closed_of_smooth_domain := fun _ k B _ _ _ _ _ _ => PolynomialIntegral_1.exists_invertible_matrix_of_composition k B

end ProjectiveVarieties_1
