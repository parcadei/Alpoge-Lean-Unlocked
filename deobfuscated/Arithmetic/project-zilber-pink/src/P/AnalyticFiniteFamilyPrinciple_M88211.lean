import P.ExistsUniformValuationBoundOfIsAlgebra_M73138
import P.ScaledFromColsWeightLe_M62021

set_option autoImplicit false
namespace PolynomialMethods.Z.ContinuousMapData
theorem pow : differential_span_height_comparison := exists_nonzero_power_sum
theorem analytic_finite_family_principle : absolute_value_extension_condition_25 := fun s i => (exists_bounded_analytic_order s i).imp fun _ h => ⟨h.1.trans (exists_uniform_valuation_bound_of_is_algebraic (by omega) (by omega)), h.2⟩
theorem analytic_polynomial_principle_1 : number_field_absolute_value_condition_49 := analytic_independence_of_injective_derivative
end PolynomialMethods.Z.ContinuousMapData
