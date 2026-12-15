import P.SharpMordellGrowthOfSharpMordellBound_M68378
import P.SharpMordellBoundAckAddFive_M05158

namespace w_arith.SmoothCurve_1

theorem ackermann_mordell_bound : sharp_mordell_growth_condition fun s => ack 19 (s + 5) := sharp_mordell_growth_of_sharp_mordell_bound sharp_mordell_bound_ack_add_five

theorem growth_condition_shifted_ackermann : chain_growth_condition fun s => ack 19 (s + 5) :=
  growth_condition_of_sharp_mordell_bound exists_field_model_of_saturation sharp_mordell_conjecture_holds_2 sharp_mordell_bound_ack_add_five

end w_arith.SmoothCurve_1
