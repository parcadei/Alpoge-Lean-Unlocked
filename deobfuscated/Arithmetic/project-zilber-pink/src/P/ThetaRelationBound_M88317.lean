import P.AdjointOrbitApproximation_M31386
import P.PadicComplexValuationPartialDeriv_M68534

set_option autoImplicit false
namespace PolynomialMethods.FiniteCoordinates
open finite_scale_index NumberFieldPolynomials_5
def theta_relation_bound (S : DerivationEmbeddingInvariance) (F : ℕ → ℕ) : Prop := ∀ D U₀ R, ContainsSpecialLinear_1 R → DyadicComplexityBounds S D U₀ R → joint_index_and_prime_data_bounds S D R → ∃ c ≤ F R, matrix_domain_data S D U₀ c
end PolynomialMethods.FiniteCoordinates
