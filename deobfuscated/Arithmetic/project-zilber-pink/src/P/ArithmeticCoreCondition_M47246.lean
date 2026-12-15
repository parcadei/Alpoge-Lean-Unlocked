import P.FiniteScaleCoreCondition_M49448
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.UniformPrimeMatrixCondition_M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
namespace finite_scale_index.period_coordinate_list
def arithmetic_core_condition_1 : Prop := RankedValueSpace.uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => integral_matrix_polynomial_bound.SubobjectUltraproduct e.𝒜
end finite_scale_index.period_coordinate_list
