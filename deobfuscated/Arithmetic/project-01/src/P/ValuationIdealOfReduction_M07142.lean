import P.EquivariantRadialContraction_M02876
import P.ExistsColumnChoiceForDetProduct_M89715

set_option autoImplicit false

namespace ProjectiveVarieties_1.W
open SmoothHypersurfaces_1.EffectiveForm_1

theorem valuation_ideal_of_reduction : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → radial_contraction_valued_subfield_condition := fun o _ _ _ _ _ _ _ _ _ φ G _ _ h n =>
  have m := PolynomialLimits.prime_specialization_of_uniformizer o.gen o.field o.prime_ideal_of_moment_bounds φ G h n
  ⟨_, m.1, m.2, fun _ => Iff.rfl⟩

end ProjectiveVarieties_1.W
