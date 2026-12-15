import P.IntermediateFieldReindexedBound_M53072
import P.PlaceEstimateOfExtensionLaws_M95354

namespace w_arith.HeightOneArithmetic
open w_arith.V.number_field_polynomial_2

theorem uniform_error_add_vojta_index : uniform_error_condition_for_place_estimates vojta_parameter_bound (fun g j d => vojta_index_bound (g + d) j) fun g j d L => L + vojta_index_bound (g + d) j :=
  field_bound_of_vojta vojta_conjecture_holds.2 intermediate_field_criterion_4

end w_arith.HeightOneArithmetic
