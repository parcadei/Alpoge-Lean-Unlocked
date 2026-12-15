import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

theorem valuation_integral_of_reduction : valuation_integrality_reduction_1 := by
  intro h_loc_84 h_arg_1261 height_ratio_le L K _ _ _ _ X n b q w hn hX hw
  refine h_arg_1261 L K n (X.exists_chart_for_parameter_fiber b) (h_loc_84 L K X n hn hX b) q w fun p hpq hp => ?_
  obtain ⟨O, hO, h_loc_3550⟩ := height_ratio_le L K n (X.exists_chart_for_parameter_fiber b) (h_loc_84 L K X n hn hX b) hn p hp
  have h : w ∈ O := hw O p hO.2.1 hpq h_loc_3550
  rw [← h_loc_3550]
  exact h

end w_arith.ValuedFieldExtensions_1
