import P.IntegralFieldRealization_M17284
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.UniformPrimeMatrixCondition_M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation MvPolynomial
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p) {M : ℕ} (N : ℕ) (a a' : integral_matrix_polynomial_bound.AnalyticLocalSection e.w C e.s M)
  (κ : transform_compatible D.n (EventuallyRingHom p)) {A : Type} [CommRing A] (j : e.W →+* A)
def uniform_laurent_series_specialization : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 34)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => LaurentSeriesSpecialization e
end finite_scale_index.RankedValueSpace
