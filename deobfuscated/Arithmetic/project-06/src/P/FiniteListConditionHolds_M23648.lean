import P.PolynomialHeightBoundsOfSizeConstraint_M35785

namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open ConstantTuple_1

theorem finite_list_condition_holds_1 : paired_variable_data_finite := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end w_arith.AllDegreesForm_1.DifferentialHypotheses
