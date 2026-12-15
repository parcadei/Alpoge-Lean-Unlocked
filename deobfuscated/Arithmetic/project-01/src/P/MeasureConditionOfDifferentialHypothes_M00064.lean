import P.ExistsMultipleOfEigenvalueMem_M99354
import P.TendstoOfFlatValuationTransfer_M26987
set_option autoImplicit false

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem measure_condition_of_differential_hypotheses : DifferentialHypotheses → chart_integral_le_tsum_lintegral := fun C _ _ _ _ _ _ _ K _ h => ⟨DifferentialNormBounds.continuous_at_gram_of_coordinates C h, DifferentialNormBounds.all C K.compact_chart_density_gluing h⟩

end ProjectiveVarieties_1.centralizes_rational_vector
