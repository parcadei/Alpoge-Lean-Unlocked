import P.RealLogEstimate_M07054
import P.PlaceEstimateOfExtensionLaws_M95354

namespace w_arith.HeightOneArithmetic
open w_arith.V.number_field_polynomial_2

theorem uniform_error_vojta_index_log_pow : uniform_error_condition_for_place_estimates vojta_parameter_bound (fun g j _ => vojta_index_bound g j) fun g j d L =>
    vojta_index_bound g j * (d * (1 + Real.log d) ^ vojta_index_bound g j + L) :=
  field_bound_of_vojta vojta_conjecture_holds.2 logarithmic_inequality

end w_arith.HeightOneArithmetic
