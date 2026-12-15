import P.ExistsRingMapsWithNilpotentImages_M58304
import P.ValuationNeighborhoodCondition_M17130

set_option autoImplicit false
namespace PolynomialMatrix_4.Q
open MvPolynomial SiegelGeometry SiegelGeometry.scalar_extension_condition_1

def polynomial_analytic_condition : Prop := ∀ (κ ι : Type) [Fintype κ] (S : κ → ℂ) (j : ι → κ) (R : ℕ), ContainsSpecialLinear_1 R → Fintype.card κ ≤ R →
  AlgebraicIndependent ℚ (S ∘ j) →
  (∀ i, ∃ P : MvPolynomial (Option ι) ℤ, P ≠ 0 ∧ ClosedProjectiveEmbedding P R (2 ^ R) ∧ aeval (fun o => S (o.elim i j)) P = 0) →
  ∃ 𝓔 : Finset (MvPolynomial κ ℤ), (∀ f ∈ 𝓔, ClosedProjectiveEmbedding f (E 5 R) (2 ^ E 5 R) ∧ aeval S f = 0) ∧
    ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval x f = 0
def polynomial_condition_of_adjoint_relation : Prop := weighted_degree_sequence_condition.finite_equations_for_tangent_minor_image → polynomial_analytic_condition → analytic_number_field_bound

end PolynomialMatrix_4.Q
