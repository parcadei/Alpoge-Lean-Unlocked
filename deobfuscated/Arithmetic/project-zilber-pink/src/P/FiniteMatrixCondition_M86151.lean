import P.DenominatorConditionOfDvd_M06951
import P.ExistsPositiveTraceRatio_M89270
import P.NormSqMulPowLeSumOfSquares_M34791
import P.PadicComplexValuationPartialDeriv_M23218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix
section h_arg_5441
variable {m : ℕ}
end h_arg_5441
theorem finite_matrix_condition_48 : multivariate_polynomial_expansion_condition := fun m => ⟨2 * m + 3, PolynomialMethods.MinimalPolynomial_3.norm_mul_pow_le_sum_of_squares_at_odd_index m⟩
end finite_scale_index.polynomial_differentiation_condition_1
