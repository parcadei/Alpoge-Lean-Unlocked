import P.AnalyticLocalSection_M94713
import P.PolynomialAtlasHypotheses_M01588

set_option autoImplicit false
namespace ProjectiveVarieties_1

theorem normalized_moments_of_uniform_hypersurfaces : NormalizedMomentBounds := fun _ _ _ _ G κ x h0 d =>
  ⟨object_condition.exists_glued_residue_data G κ x h0 fun z => d (((MvPolynomial.eval x).map_det _).trans z), object_condition.jacobian_minor_criterion_1 x⟩

end ProjectiveVarieties_1
