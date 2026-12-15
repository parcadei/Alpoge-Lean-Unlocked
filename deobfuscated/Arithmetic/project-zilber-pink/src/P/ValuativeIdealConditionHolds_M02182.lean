import P.ExistsBoundAfterMatrixMap_M37746
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExplicitInequalities_M50284
import P.ValuativeIdealCondition_M31773
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
variable {g g' s s' : transform_compatible n R} {w w' : complex_vector_locus l}
theorem valuative_ideal_condition_holds : valuative_ideal_condition :=
  PolynomialMethods.ArithmeticPolynomial_4.determinant_equations_of_frame zilber_pink_height_bound_holds_2 (PolynomialMethods.growth_subalgebra.uniform_bound_of_galois_measure PolynomialMethods.ArithmeticPolynomial_4.graded_fraction_generators_exist).aut
end finite_scale_index.growth_subalgebra
