import P.RadicalModuleHypotheses_M20782
import P.ExistsSimultaneousValuationWitness_M91121

set_option autoImplicit false
namespace ProjectiveVarieties_1

theorem field_extension_of_analytic_coordinates : analytic_section_coordinate_condition → field_extension_type := fun _ _ K L _ _ _ O O' f I h => ValuationIdeal_1.vanishing_of_monomial_relations (algebraMap K L) O O' f I h

end ProjectiveVarieties_1
