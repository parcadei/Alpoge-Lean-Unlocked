module
public import P.PeriodMatrixFactor_M88359

@[expose] public section

namespace Corollaries_1.Curves_1
open w_arith.V.EffectiveForm_1

theorem number_field_absolute_value_criterion_2 : absolute_value_condition_93 := by
  intro h_loc_2306 hWr h_arg_105 h_loc_9780 h_arg_12313 h_arg_8916 h_arg_3485 h_arg_10890 h_loc_17475 uniform_number_field_tuple_estimate h_arg_14177 G G' h_le_8207 h_loc_4793
  have hG : Num_100 G := h_le_8207.1
  have lift_compatibility_1 : Num_100 G^[3] := (h_loc_17475 G hG).2.1 2
  have hMod := h_arg_8916 h_loc_17475 (h_arg_105 h_loc_2306 hWr) h_loc_9780 G^[3] lift_compatibility_1 (h_arg_12313 h_loc_17475 G hG)
  rw [← Function.iterate_mul] at hMod
  exact h_arg_10890 h_loc_17475 uniform_number_field_tuple_estimate h_arg_14177 G G' h_le_8207 h_loc_4793 hMod (h_arg_3485 h_loc_17475 uniform_number_field_tuple_estimate G hG)

end Corollaries_1.Curves_1
