module
public import P.DedekindExtensionCondition_M18511

@[expose] public section

namespace w_arith.AbelianHeights_1

theorem field_algebra_criterion_3 : affine_model_form_smul := by
  intro g L K _ _ _ m c hc
  change ((algebraMap L m.ring c * m.coeff : m.ring) : K) • _ = algebraMap L K c • m.gram_form_eq_quadratic_of_sum
  rw [AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, mul_smul]
  rfl

end w_arith.AbelianHeights_1
