import P.IsIntegralOfPrimeLocalTests_M05561
import P.ExistsBoundedAnnihilatorOfAeval_M86607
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
variable {i j : Fin n} {m : ℤ} {ν μ ρ : Fin l → ℤ} {Λ Λ' : IntegralLieBracketBasis l} {Ψ : Set (Fin l → ℤ)} {g g' u : transform_compatible n R}
section
variable {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R))
include h2
variable (s : Function.Surjective φ)
include s
end
section
variable (γ : PairedRepresentationBounds H R) (z : ∀ v ∈ Λ', v ∈ Λ ∧ v ⬝ᵥ μ = 0)
include γ z
end
variable (γ : SeparatedWeightHypotheses H R) (δ : SeparatedWeightBounds H R)
include γ δ
omit γ δ
theorem Std.standard_determinant_equations (σ : Std H) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds l).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds H))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧ ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → SeparatedWeightHypotheses H R ∧ SeparatedWeightBounds H R :=
  PolynomialMethods.ArithmeticPolynomial_4.exi_101 1 σ.exists_factorial_unit_threshold_of_std fun _ => PolynomialMethods.ArithmeticPolynomial_4.weighted_basis_extension_bound σ.exists_factorial_unit_threshold_of_std (PolynomialMethods.growth_subalgebra.exists_factorial_unit_threshold σ)
end finite_scale_index.growth_subalgebra
