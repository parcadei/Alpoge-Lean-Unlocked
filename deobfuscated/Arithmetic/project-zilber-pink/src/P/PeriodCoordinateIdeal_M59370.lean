import P.ExistsResidueSpecialization_M71452
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.StandardDeterminantEquations_M22567
import P.IdealRepresentationCondition_M79009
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
open IsLocalRing
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : IntegralLieBracketBasis l}
variable {p : ℕ} {W : Type} [CommRing W] [IsLocalRing W] {σ : W →+* W}
theorem period_coordinate_ideal (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) : period_coordinate_list.ideal_matrix_condition := fun s => by
  obtain ⟨c, -, hc⟩ := s.hH.1.standard_determinant_equations
  refine ⟨c + 17, by omega, ?_⟩
  rintro p e rfl hp k S
  obtain ⟨γ, δ⟩ := hc c le_rfl _ ((regular_prime_endomorphism exists_bounded_degree_coefficients e).factorial_mem_prime_of_log_norm_bound (by omega))
  exact separated_weight_comparison (regular_prime_endomorphism exists_bounded_degree_coefficients e) (by omega) γ δ
end finite_scale_index.growth_subalgebra
