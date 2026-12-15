module
public import P.SquareCornerBounds_M12944
import P.PolynomialSizeBoundsMono_M60427
import P.AbsoluteValueValuationEstimate_M03616
import P.TwiceAddTwoLePow_M00819
import P.AbsoluteValueValuationCriterion_M75747

namespace w_arith.V.number_field_polynomial_2

public theorem absolute_value_valuation_property_2 : valuation_absolute_value_property := fun hC hB hR hL hD hI h_arg_7972 hW =>
  absolute_value_valuation_criterion_1 (absolute_value_valuation_estimate_1 hC hR hL hD h_arg_7972) (absolute_value_valuation_estimate hC hB hR hL hD hI hW)
    (nonarchimedean_valuation_criterion hC hB hR hL hD hW)

end w_arith.V.number_field_polynomial_2
