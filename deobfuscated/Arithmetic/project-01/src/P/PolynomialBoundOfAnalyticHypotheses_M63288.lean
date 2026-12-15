import P.FiniteRelationWitnesses_M99403
import P.FinrankAdjoinLeCardOfGaloisLabels_M54544

set_option autoImplicit false
namespace SmoothHypersurfaces_1.EffectiveForm_1

theorem polynomial_bound_of_analytic_hypotheses : uniform_variable_power_mem_homogeneous_span := fun n e L _ P he hP h i => by
  simpa only [Fintype.card_fin] using ad_on_lower_blocks.pow_mem_span_of_homogeneous he P hP h i

end SmoothHypersurfaces_1.EffectiveForm_1
