import P.FieldRangeLeOfRatiosGenerate_M86899
import P.ExistsQuarticDuplicationMatrix_M61875
set_option autoImplicit false

namespace UniformPoints_1.FieldArithmetic_3

theorem rel : UniformPoints_1.siegel_family_number_field_valuation_condition := ⟨_, ComputableDegreeBounds.power_series_map_of_derivations, fun _ _ _ _ _ _ hN X L _ _ ξ a b c h ha hb => ComputableDegreeBounds.prime_specialization_of_uniformizer hN X L ξ a b c h ha hb⟩

end UniformPoints_1.FieldArithmetic_3
