import P.FrobeniusFiltrationDegreeBound_M81264
import P.ThetaTranslateMono_M21632

namespace w_arith.EffectiveForm_1
open IntermediateFieldIndependence_2 FiniteSupportSpan

theorem polynomial_relation_over_subfield : parameter_interpolation_condition := fun L _ _ _ _ _ _ _ =>
  { exists_integral_tuple_nonvanishing := canonical_support_card_le L
    form := frame_section_height_le L
    aev_100 := frame_derivative_height_le L
    single := exists_function_with_unique_zero_place L
    param := exists_bounded_uniformizer L
    mem := exists_uniformizer_regular_quotient L
    rank := finrank_frame_eq_genus L
    ext := frame_ext L }

end w_arith.EffectiveForm_1
