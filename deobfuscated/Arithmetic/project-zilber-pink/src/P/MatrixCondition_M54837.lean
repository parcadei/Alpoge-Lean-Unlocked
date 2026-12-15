import P.IsIntegralOfPrimeLocalTests_M31729
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ScaleBoundOfTupleClosure_M74691
import P.MatrixCompatibilityCondition_M09353
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PolynomialIdeal_4
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration MatrixModules
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open growth_subalgebra.binary_lie_comparison_property (exi_103 exists_uniform_fixed_space_bounds)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials)
open LT.A (InvariantTensorStabilizer)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {l : ℕ} {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {H : WeightedLieBasis D.n l} {P : transform_compatible D.n ℂ}
theorem matrix_condition : matrix_compatibility_condition :=
  fun w dyadic_quadratic_valuation_bound galois_valuation_estimate => PolynomialMethods.ArithmeticPolynomial_4.scale_bound_of_tuple_closure (prime_matrix_of_valuation w dyadic_quadratic_valuation_bound galois_valuation_estimate) (PolynomialMethods.growth_subalgebra.prime_bound_of_tuple_closure w)
end finite_scale_index.period_coordinate_list.PolynomialIdeal_4
