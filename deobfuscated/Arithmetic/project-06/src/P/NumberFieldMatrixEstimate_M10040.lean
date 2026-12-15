import P.EvaluationLogHeightSum_M91223

noncomputable section
namespace w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
open NumberField w_arith.V.number_field_polynomial_2

theorem number_field_matrix_estimate_2 : place_element_condition_mono := by
  intro F _ _ s ι N Λ Λ' x Z hΛ int_109
  exact ⟨fun w a l => (int_109.1 w a l).trans (Real.exp_le_exp.mpr hΛ), int_109.2⟩

end w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
