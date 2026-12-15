import P.PeriodSeriesRelation_M58040

namespace w_arith.V.number_field_polynomial_2
open valuation_extension_of_uniform_error_bounds

theorem finite_place_condition_holds_5 : valuation_extension_of_uniform_error_bounds := by
  intro hPL h_loc_16078 h_loc_8440 hLP h_loc_752 hSR hCe h_arg_6683 hBC h_arg_5723 h_le_2196 h_loc_23403 e err hDF
  exact number_field_valuation_exponent_bound hPL h_loc_16078 h_loc_8440 hLP h_loc_752 hSR hCe h_arg_6683 hBC h_arg_5723 h_le_2196 (h_loc_23403 e err hDF) valuation_index_bound _ _ fun g j =>
    exists_rank_level_size_bounds ((Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))

end w_arith.V.number_field_polynomial_2
