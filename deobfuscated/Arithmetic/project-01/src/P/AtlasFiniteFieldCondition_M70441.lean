import P.IntegralValuationPresentation_M93984
import P.ExistsIntermediateFieldWithIndepGenera_M16555

namespace ProjectiveVarieties_1.B

theorem atlas_finite_field_condition : ArithmeticAtlasHypotheses → prime_ideal_condition_1 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom h ht hχ => polynomial_map_differential_condition.prime_specialization_of_uniformizer hom h ht hχ

end ProjectiveVarieties_1.B
