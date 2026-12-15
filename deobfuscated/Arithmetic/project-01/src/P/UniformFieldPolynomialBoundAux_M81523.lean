import P.DifferentialValuationEstimate_M36587
import P.NumberFieldEvaluationEstimate_M12630

set_option autoImplicit false
theorem UniformPoints_1.ValuedFieldPolynomials_1.uniform_field_polynomial_bound_aux : UniformPoints_1.differential_valuation_field_generation_condition := fun ⟨c, hc, H⟩ => ⟨c, hc, fun σ _ _ _ _ ι κ _ _ _ π q w l =>
  UniformPoints_1.ValuedFieldPolynomials_1.exists_quartic_duplication_matrix π (fun α q w => H σ ι κ α π q w l) q w⟩
