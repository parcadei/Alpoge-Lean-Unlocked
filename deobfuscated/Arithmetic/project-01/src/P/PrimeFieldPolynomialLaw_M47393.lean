import P.MvPolynomialSystemCondition_M49028

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem prime_field_polynomial_law : ev_rename_polynomial_variables := by
  intro p _ K _ S _ _ ι ι' n f z G
  exact (aeval_rename _ _ G).trans rfl

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
