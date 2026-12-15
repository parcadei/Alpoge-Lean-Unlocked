import P.UniformHypersurfaceHypotheses_M11232
import P.IsForm_M63441
import P.BihomogeneousAtlasHypotheses_M32477

namespace ProjectiveVarieties_1.K

structure EffectiveReductionBounds : Prop where
  plain : UniformHypersurfaceHypotheses → subfield_valuation_condition_2 → ExtensionData.subfield_valuation_condition_2
  base : D.DedekindValuationHypotheses → B.valuation_unit_test_condition → special_linear_absolute_valuation_condition → ExtensionData.Base

end ProjectiveVarieties_1.K
