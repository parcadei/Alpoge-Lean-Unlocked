import P.ThetaTableSizeLeIterate_M67417
import P.ExistsDualCoefficientsOfSeparation_M34317
import P.SumCoeffUpdateRowDet_M18812
import P.ThetaPolynomialValueEqTsum_M16906

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

theorem skolem_bound_holds : skolem_bound_condition :=
  skolem_bound_condition.skolem_bound_of_polynomial_conditions (fun g M τ c hτ => (theta_monomial_powerset_expansion g M τ c hτ).1)
    skolem_bound_condition.polynomial_interpolation_property skolem_bound_condition.polynomial_product_criterion skolem_bound_condition.polynomial_determinant_identity


end w_arith.AbelianHeights_1.GradedOperatorExpansion
