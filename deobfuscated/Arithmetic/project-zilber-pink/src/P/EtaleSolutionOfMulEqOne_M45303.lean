import P.DeterminantEquationsOfSpecialLinear_M71022
import P.InverseEntriesDependent_M63827

set_option autoImplicit false
set_option exponentiation.threshold 999
namespace PolynomialMethods.ArithmeticPolynomial_4
open finite_scale_index PolynomialMethods.Y
theorem etale_solution_of_mul_eq_one [LocalScaleSystem] {n : ℕ} {P Q : transform_compatible n ℂ} (i : P * Q = 1) : EtaleSolution ((WeightedIrreducibilityBounds n).eve_100 (WeightedIrreducibilityBounds P)) (WeightedIrreducibilityBounds Q) (arithmetic_function_family_of_intertwining 1) :=
  haveI := normalized_inverse_data_comp (S := (WeightedIrreducibilityBounds n).eve_100 (WeightedIrreducibilityBounds P)) (T := (WeightedIrreducibilityBounds n).eve_100 (WeightedIrreducibilityBounds P)) (U := WeightedIrreducibilityBounds Q) 9 fun R b h =>
    Matrix.inv_eq_right_inv i ▸ (Pol_101.finite_matrix_criterion_4 R n P b h.1 h.2).2
  inferInstance
end PolynomialMethods.ArithmeticPolynomial_4
