import P.NormKroneckerEqMul_M86032
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.UniformPrimeMatrixCondition_M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.A
open Matrix IsHypersurfacePresentation K
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses GermExpressionBound admissible_real_coordinates AnalyticLocalSection)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p M M' d d' : ℕ} {y y' y'' z z' : complex_coordinate_condition D.n ℝ} {α β : transform_compatible D.n ℚ} {γ γ' : matrix_transformation_group D.n}
  {a a' a'' b k k' η : transform_compatible D.n (EventuallyRingHom p)}
def weighted_pullback_intertwining : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 8)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => ∀ d α, WeightedPullbackData D D d α → skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.power_series_evaluation_condition x y E →
  ∃ g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ), E * intermediate_field_of_polynomial_hypotheses α = g * E
section
variable {v : integral_matrix_polynomial_bound.PadicComplexValuation p}
variable [Fact p.Prime] {s : integral_matrix_polynomial_bound.ValuativeRankOneBounds} {c : AnalyticLocalSection v C s M} {x x' : c.R →+* v.V} {E E' : Matrix (Fin s.N) (Fin D.n) ℂ}
end
variable [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p)
variable {e}
variable (h3 : 3 < p)
include h3
end finite_scale_index.RankedValueSpace.A
