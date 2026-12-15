module
public import P.AddLeOfErrorBound_M66110

@[expose] public section

namespace w_arith.MonotoneChainCompleteness
open w_arith.V.EffectiveForm_1

theorem local_valuation_condition_holds_4 : local_valuation_condition_7 := by
  intro hPL h_loc_16078 h_loc_5254 hFE hCF G G' hL hS h_loc_7162 hBC h_loc_1261 h_ne_zero_1014 h_loc_18499 h_le_2196
  exact ⟨fun h_mem_2241 => local_valuation_condition_7.arithmetic_bound_of_vojta_1 hPL h_loc_16078 h_loc_5254 hFE hCF hL.1 hS h_loc_7162 hBC h_loc_1261 h_ne_zero_1014 h_loc_18499 h_le_2196 h_mem_2241
      (fun g d => (local_valuation_condition_7.iterate_growth_bounds_1 hL g d).1) (fun g d L h_lt_325 => (local_valuation_condition_7.iterate_growth_bounds_1 hL g d).2 L h_lt_325),
    fun h_mem_2241 => local_valuation_condition_7.arithmetic_bound_of_vojta_1 hPL h_loc_16078 h_loc_5254 hFE hCF hL.1 hS h_loc_7162 hBC h_loc_1261 h_ne_zero_1014 h_loc_18499 h_le_2196 h_mem_2241
      (fun g d => (local_valuation_condition_7.log_factorial_growth_bound hL g d).1) (fun g d L h_lt_325 => (local_valuation_condition_7.log_factorial_growth_bound hL g d).2 L h_lt_325)⟩

end w_arith.MonotoneChainCompleteness
