import P.CompatibleLevelOperators_M07053

set_option autoImplicit false
namespace finite_scale_index.is_adjoint_weight_basis
open W (valuative_differential_condition bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation TaggedMatrixPreservation Int)
def integer_coordinate_condition_1 : Prop := ∀ (D D' : IsHypersurfacePresentation) p (N X : ℕ), valuative_differential_condition D → valuative_differential_condition D' → bounded_presentation_embedding D' D p N X → ∃ j : complex_coordinate_condition D'.n ℝ → ℂ, D'.DifferentiablePointGerm j ∧
  (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ D'.norm_kronecker_eq_mul M', ∃ γ ∈ D.norm_kronecker_eq_mul M, polynomial_differentiation_condition_1.pairing_condition_of_abs_det_le γ * p = p * polynomial_differentiation_condition_1.pairing_condition_of_abs_det_le γ') → D.OrthogonalTripotentDecomposition M w f →
    D'.OrthogonalTripotentDecomposition M' (D.n / D'.n * w) fun y => j y ^ w * f (aeval_eq_zero_iff_of_prime_relation p y)) ∧ ∀ M w r (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) Δ M' k f, TaggedMatrixPreservation D M w z Δ →
      0 < M' → D'.OrthogonalTripotentDecomposition M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (aeval_eq_zero_iff_of_prime_relation p y)
end finite_scale_index.is_adjoint_weight_basis
