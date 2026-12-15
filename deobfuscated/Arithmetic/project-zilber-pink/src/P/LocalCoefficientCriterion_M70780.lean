import P.ExistsUniformValuationBoundOfIsAlgebra_M66892
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.StandardDeterminantEquations_M22567
import P.MatrixMembershipDescentOfFieldMap_M02416
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.ValuedPolynomialModules
open Matrix finite_scale_index.L binary_lie_comparison_property
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {Λ Λ' : IntegralLieBracketBasis l} {ν μ ρ q q' : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' : transform_compatible n R} {ϖ : Rˣ}
variable {R' : Type} [CommRing R'] (φ : R →+* R')
end
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {g g' b : transform_compatible n K} (φ : IsUniformizer_1 O ϖ)
include φ
variable (γ' : PolynomialMatrixConditions H O.toSubring)
include γ'
omit φ γ'
theorem local_coefficient_criterion : RankedValueSpace.matrix_membership_descent_of_field_map := fun _ _ _ σ => σ.standard_determinant_equations.projective_point_condition_mono fun c h => ⟨h.1, fun _ K _ _ _ ι ok _ =>
  height_bound_of_embedding_conjugacy ⟨(h.2 c le_rfl K ok.unit').1, (h.2 c le_rfl K ok.unit').2⟩ ι⟩
end finite_scale_index.growth_subalgebra.ValuedPolynomialModules
