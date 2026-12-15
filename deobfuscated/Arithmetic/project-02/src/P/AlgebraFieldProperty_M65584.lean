import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

theorem algebra_field_property : field_polynomial_condition_5 := by
  intro h_arg_10890 h_arg_14038 F K _ _ _ _ hK
  obtain ⟨t, ht, -⟩ := hK.1
  have exc_101 : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  obtain ⟨G⟩ := h_arg_10890 F K t exc_101
  obtain ⟨C, -, -, hC, -⟩ := h_arg_14038 F K t G hK ht
  exact ⟨C, hC⟩

end w_arith.SmoothCurve_1
