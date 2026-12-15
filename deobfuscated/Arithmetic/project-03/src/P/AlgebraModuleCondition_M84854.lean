module
public import P.FiniteFieldConditionOfPolynomialData_M50270

public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1

theorem algebra_module_condition : multivariate_polynomial_condition_90 := by
  intro B K ι T L _ _ _ _ _ _ _ y j hj hf hr a c
  have hinj : Function.Injective
      (Algebra.TensorProduct.map j (AlgHom.id B (exists_chart_for_parameter_fiber B y c))) :=
    Module.Flat.rTensor_preserves_injective_linearMap j.toLinearMap hj
  refine comap_nonZeroDivisors_le_of_injective hinj ?_
  simpa using hr a c

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
