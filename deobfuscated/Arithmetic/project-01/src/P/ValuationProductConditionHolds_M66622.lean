module
public import P.VojtaBoundTransfer_M71467
public import P.VojtaOfLocalArithmetic_M10999

@[expose] public section

namespace w_arith.MonotoneChainCompleteness

theorem valuation_product_condition_holds : number_field_valuation_product_condition := fun hL h_loc_14065 contains_special_linear_2 h_loc_6143 h_arg_14714 formHeight_1 h_arg_1949 h_arg_8610 h_arg_7048 _ h_loc_9701 _ ↦
  ⟨number_field_valuation_product_condition.vojta_bound_transfer hL h_loc_14065 contains_special_linear_2 h_loc_6143 h_arg_14714 formHeight_1 h_arg_1949 h_arg_8610 h_arg_7048 h_loc_9701,
    number_field_valuation_product_condition.vojta_of_local_arithmetic hL h_loc_14065 contains_special_linear_2 h_loc_6143 h_arg_14714 formHeight_1 h_arg_1949 h_arg_8610 h_arg_7048 h_loc_9701⟩

end w_arith.MonotoneChainCompleteness
